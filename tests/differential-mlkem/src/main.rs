//! The compiled crate `libcrux-ml-kem`, as the reference process of the ML-KEM differential tests
//! (`lake exe mlkem_differential_tests`), which compare it with the translated Lean on the same
//! inputs. It reads requests on standard input, one per line, and answers each with one line; bytes
//! are uppercase hexadecimal.
//!
//! `differential-mlkem PATH SET`, where `SET` is `512`, `768` or `1024`, calls the functions of
//! `libcrux_ml_kem::mlkemSET::portable`, the ones that `Translated/` translates, if `PATH` is
//! `portable`, and the functions of `libcrux_ml_kem::mlkemSET` itself if it is `default`. Those
//! are the ones the crate's users call: they choose at run time between the portable code and the
//! code with AVX2 or Neon instructions, which is not translated.
//!
//! * `I`: the code that `PATH` runs on this processor, `portable`, `avx2` or `neon`.
//! * `G SEED`: the encapsulation and the decapsulation key from the 64 bytes `d ‖ z`.
//! * `E EK M`: the shared secret and the ciphertext for the message `M`.
//! * `D DK C`: the shared secret.
//! * `P EK`, `S DK C`: `validate_public_key` and `validate_private_key`, `ACCEPT` or `REJECT`.
//! * `Q`: exit.

use libcrux_ml_kem::{mlkem1024, mlkem512, mlkem768};
use std::io::{BufRead, Write};

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02X}")).collect()
}

/// The `N` bytes of a request's field.
fn unhex<const N: usize>(s: &str) -> [u8; N] {
    assert!(s.len() == 2 * N, "expected {N} bytes, not {} digits", s.len());
    core::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("hexadecimal"))
}

fn verdict(accepted: bool) -> String {
    if accepted { "ACCEPT" } else { "REJECT" }.into()
}

/// The code that the crate's own functions choose on this processor, by the crate's own test.
fn default_code() -> &'static str {
    if libcrux_platform::simd256_support() {
        "avx2"
    } else if libcrux_platform::simd128_support() && cfg!(target_arch = "aarch64") {
        "neon"
    } else {
        "portable"
    }
}

/// The answer to one request, by the functions of the module `$set`.
macro_rules! kem {
    ($set:path, $code:expr) => {
        |fields: &[&str]| -> String {
            use $set as kem;
            match fields {
                ["I"] => $code.into(),
                ["G", seed] => {
                    let keys = kem::generate_key_pair(unhex(seed));
                    format!("{} {}", hex(keys.pk()), hex(keys.sk()))
                }
                ["E", ek, m] => {
                    let (c, key) = kem::encapsulate(&unhex(ek).into(), unhex(m));
                    format!("{} {}", hex(&key), hex(c.as_slice()))
                }
                ["D", dk, c] => hex(&kem::decapsulate(&unhex(dk).into(), &unhex(c).into())),
                ["P", ek] => verdict(kem::validate_public_key(&unhex(ek).into())),
                ["S", dk, c] => {
                    verdict(kem::validate_private_key(&unhex(dk).into(), &unhex(c).into()))
                }
                _ => panic!("unknown request {fields:?}"),
            }
        }
    };
}

fn serve(answer: impl Fn(&[&str]) -> String) {
    let mut out = std::io::stdout().lock();
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("a line of input");
        let fields: Vec<&str> = line.split_whitespace().collect();
        if fields == ["Q"] {
            break;
        }
        writeln!(out, "{}", answer(&fields)).expect("writing the answer");
        out.flush().expect("writing the answer");
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args[..] {
        ["portable", "512"] => serve(kem!(mlkem512::portable, "portable")),
        ["portable", "768"] => serve(kem!(mlkem768::portable, "portable")),
        ["portable", "1024"] => serve(kem!(mlkem1024::portable, "portable")),
        ["default", "512"] => serve(kem!(mlkem512, default_code())),
        ["default", "768"] => serve(kem!(mlkem768, default_code())),
        ["default", "1024"] => serve(kem!(mlkem1024, default_code())),
        _ => {
            eprintln!("usage: differential-mlkem portable|default 512|768|1024");
            std::process::exit(2);
        }
    }
}
