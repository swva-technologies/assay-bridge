//! Runs the eight x86 intrinsics of `libcrux-sha2`'s SHA-NI compression on this processor and
//! prints each call with its result, one per line, for `lake exe intrinsic_tests` to compare with
//! the Lean model (`Bridge/X86/Intrinsics.lean`).
//!
//! A line is `name imm8 operands... result`; a 128-bit register is 32 hexadecimal digits, bit 0
//! last, as `u128`; a 32-bit word is 8. Inputs are pseudorandom (xorshift64, seeded by the first
//! argument, 1 by default), with zeros and all-ones mixed in; the intrinsics that take an
//! immediate are called with every value it can have. The program fails if the processor does
//! not have the SHA extensions, SSSE3 and SSE4.1.
//!
//! Usage: `cargo run --release -- [SEED] [CASES]`.

use std::arch::x86_64::{
    __m128i, _mm_add_epi32, _mm_alignr_epi8, _mm_extract_epi32, _mm_set_epi32,
    _mm_sha256msg1_epu32, _mm_sha256msg2_epu32, _mm_sha256rnds2_epu32, _mm_shuffle_epi32,
};
use std::fmt::Write as _;
use std::io::Write as _;

/// The pseudorandom inputs.
struct Inputs(u64);

impl Inputs {
    fn word64(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    /// A 32-bit word: one in eight is 0 or all ones.
    fn word(&mut self) -> u32 {
        let x = self.word64();
        match x & 15 {
            0 => 0,
            1 => u32::MAX,
            _ => (x >> 32) as u32,
        }
    }

    /// A register: its four words drawn as by `word`.
    fn reg(&mut self) -> u128 {
        (0..4).fold(0u128, |r, _| (r << 32) | u128::from(self.word()))
    }
}

fn to_m128(x: u128) -> __m128i {
    // SAFETY: both types are 16 bytes and every bit pattern is valid in both.
    unsafe { std::mem::transmute::<u128, __m128i>(x) }
}

fn of_m128(x: __m128i) -> u128 {
    // SAFETY: as in `to_m128`.
    unsafe { std::mem::transmute::<__m128i, u128>(x) }
}

/// Calls `$f::<IMM8>` with the immediate `$imm`, for each value in the list.
macro_rules! with_imm8 {
    ($imm:expr, $f:ident $args:tt, [$($n:literal)*]) => {
        match $imm {
            $($n => $f::<$n> $args,)*
            _ => unreachable!(),
        }
    };
}

/// Calls `$f::<IMM8>` for an immediate from 0 to 255.
macro_rules! with_byte {
    ($imm:expr, $f:ident $args:tt) => {
        with_imm8!($imm, $f $args, [
        0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34
        35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62 63 64 65 66
        67 68 69 70 71 72 73 74 75 76 77 78 79 80 81 82 83 84 85 86 87 88 89 90 91 92 93 94 95 96 97 98
        99 100 101 102 103 104 105 106 107 108 109 110 111 112 113 114 115 116 117 118 119 120 121 122
        123 124 125 126 127 128 129 130 131 132 133 134 135 136 137 138 139 140 141 142 143 144 145 146
        147 148 149 150 151 152 153 154 155 156 157 158 159 160 161 162 163 164 165 166 167 168 169 170
        171 172 173 174 175 176 177 178 179 180 181 182 183 184 185 186 187 188 189 190 191 192 193 194
        195 196 197 198 199 200 201 202 203 204 205 206 207 208 209 210 211 212 213 214 215 216 217 218
        219 220 221 222 223 224 225 226 227 228 229 230 231 232 233 234 235 236 237 238 239 240 241 242
        243 244 245 246 247 248 249 250 251 252 253 254 255
        ])
    };
}

#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
fn run(inputs: &mut Inputs, cases: usize, out: &mut String) {
    let mut line = |s: String| {
        out.push_str(&s);
        out.push('\n');
    };
    for _ in 0..cases {
        let (e3, e2, e1, e0) = (inputs.word(), inputs.word(), inputs.word(), inputs.word());
        let r = of_m128(_mm_set_epi32(e3 as i32, e2 as i32, e1 as i32, e0 as i32));
        line(format!(
            "set_epi32 0 {e3:08x} {e2:08x} {e1:08x} {e0:08x} {r:032x}"
        ));
        let (a, b, k) = (inputs.reg(), inputs.reg(), inputs.reg());
        let (ma, mb, mk) = (to_m128(a), to_m128(b), to_m128(k));
        let r = of_m128(_mm_add_epi32(ma, mb));
        line(format!("add_epi32 0 {a:032x} {b:032x} {r:032x}"));
        let r = of_m128(_mm_sha256msg1_epu32(ma, mb));
        line(format!("sha256msg1 0 {a:032x} {b:032x} {r:032x}"));
        let r = of_m128(_mm_sha256msg2_epu32(ma, mb));
        line(format!("sha256msg2 0 {a:032x} {b:032x} {r:032x}"));
        let r = of_m128(_mm_sha256rnds2_epu32(ma, mb, mk));
        line(format!("sha256rnds2 0 {a:032x} {b:032x} {k:032x} {r:032x}"));
        let imm = (inputs.word64() >> 56) as i32;
        let r = of_m128(with_byte!(imm, _mm_shuffle_epi32(ma)));
        line(format!("shuffle_epi32 {imm} {a:032x} {r:032x}"));
        let r = of_m128(with_byte!(imm, _mm_alignr_epi8(ma, mb)));
        line(format!("alignr_epi8 {imm} {a:032x} {b:032x} {r:032x}"));
        let imm = (inputs.word64() >> 62) as i32;
        let r = with_imm8!(imm, _mm_extract_epi32(ma), [0 1 2 3]) as u32;
        line(format!("extract_epi32 {imm} {a:032x} {r:08x}"));
    }
    // Every immediate at least once, whatever the number of cases.
    for imm in 0..256 {
        let (a, b) = (inputs.reg(), inputs.reg());
        let (ma, mb) = (to_m128(a), to_m128(b));
        let r = of_m128(with_byte!(imm, _mm_shuffle_epi32(ma)));
        line(format!("shuffle_epi32 {imm} {a:032x} {r:032x}"));
        let r = of_m128(with_byte!(imm, _mm_alignr_epi8(ma, mb)));
        line(format!("alignr_epi8 {imm} {a:032x} {b:032x} {r:032x}"));
        if imm < 4 {
            let r = with_imm8!(imm, _mm_extract_epi32(ma), [0 1 2 3]) as u32;
            line(format!("extract_epi32 {imm} {a:032x} {r:08x}"));
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let seed: u64 = args
        .first()
        .map_or(1, |s| s.parse().expect("SEED is a number"));
    let cases: usize = args
        .get(1)
        .map_or(10_000, |s| s.parse().expect("CASES is a number"));
    let present = std::arch::is_x86_feature_detected!("sha")
        && std::arch::is_x86_feature_detected!("ssse3")
        && std::arch::is_x86_feature_detected!("sse4.1");
    if !present {
        eprintln!("this processor lacks the SHA extensions, SSSE3 or SSE4.1");
        std::process::exit(2);
    }
    let mut inputs = Inputs(seed.max(1));
    let mut out = String::new();
    let _ = writeln!(out, "# seed {seed}, {cases} cases");
    // SAFETY: the features `run` enables are present, checked above.
    unsafe { run(&mut inputs, cases, &mut out) };
    std::io::stdout()
        .write_all(out.as_bytes())
        .expect("cannot write the cases");
}
