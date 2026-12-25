//! The compiled `fips205` fork and its vendored hash crates, as the reference process of the
//! differential tests (`lake exe differential_tests`), which compare them with the translated
//! Lean on the same inputs. It reads requests on standard input, one per line, and answers each
//! with one line; bytes are lowercase hexadecimal, `-` for none.
//!
//! `differential sign SET`, where `SET` is `SHAKE-128s`, `SHA2-128f` and so on, speaks the
//! protocol of Assay's `Assay.Kat.Differential` (its driver of NIST's signature API):
//!
//! * `S SEED MSG`: seed NIST's AES-256 CTR DRBG with the 48-byte `SEED`, generate a key pair with
//!   `try_keygen_with_rng` and sign `MSG` with `try_sign_with_rng`, hedged, with an empty context,
//!   both drawing from that generator. Answers `OK PK SK SM`, where `SM` is `MSG` followed by the
//!   signature, or `FAIL` if either function returns an error.
//! * `V PK SM`: split `SM` into a message and a signature of the parameter set's length and
//!   verify it with an empty context. Answers `ACCEPT MSG` or `REJECT`; a public key that does not
//!   deserialize is rejected.
//! * `Q`: exit.
//!
//! `differential hash` answers `H NAME LEN MSG` with the output of the hash function `NAME`
//! (`SHA3_224`, `SHA3_256`, `SHA3_384`, `SHA3_512`, `SHAKE128`, `SHAKE256` of
//! `libcrux_sha3::portable`, and `SHA224`, `SHA256`, `SHA384`, `SHA512` of `libcrux_sha2`) on
//! `MSG`, written into a buffer of `LEN` bytes, the functions that `Translated/` translates. On a
//! processor with the SHA extensions, `libcrux_sha2`'s SHA-256 runs its SHA-NI branch.

use aes::cipher::{generic_array::GenericArray, BlockEncrypt, KeyInit};
use aes::Aes256;
use fips205::traits::{KeyGen, SerDes, Signer, Verifier};
use libcrux_sha2::Digest;
use rand_core::{CryptoRng, RngCore};
use std::io::{BufRead, Write};

/// NIST's AES-256 CTR DRBG of the PQC known-answer generator (`rng.c`), without personalization.
struct Drbg {
    key: [u8; 32],
    v: [u8; 16],
}

impl Drbg {
    fn new(entropy: &[u8; 48]) -> Self {
        let mut drbg = Drbg { key: [0; 32], v: [0; 16] };
        drbg.update(Some(entropy));
        drbg
    }

    fn block(&mut self) -> [u8; 16] {
        for b in self.v.iter_mut().rev() {
            if *b == 0xff {
                *b = 0;
            } else {
                *b += 1;
                break;
            }
        }
        let mut block = GenericArray::clone_from_slice(&self.v);
        Aes256::new(GenericArray::from_slice(&self.key)).encrypt_block(&mut block);
        block.into()
    }

    fn update(&mut self, provided: Option<&[u8; 48]>) {
        let mut temp = [0u8; 48];
        for chunk in temp.chunks_mut(16) {
            chunk.copy_from_slice(&self.block());
        }
        if let Some(provided) = provided {
            temp.iter_mut().zip(provided).for_each(|(t, p)| *t ^= p);
        }
        self.key.copy_from_slice(&temp[..32]);
        self.v.copy_from_slice(&temp[32..]);
    }
}

/// Each request for bytes is one call of `randombytes`.
impl RngCore for Drbg {
    fn next_u32(&mut self) -> u32 { unimplemented!("fips205 draws only bytes") }

    fn next_u64(&mut self) -> u64 { unimplemented!("fips205 draws only bytes") }

    fn fill_bytes(&mut self, out: &mut [u8]) {
        for chunk in out.chunks_mut(16) {
            let block = self.block();
            chunk.copy_from_slice(&block[..chunk.len()]);
        }
        self.update(None);
    }

    fn try_fill_bytes(&mut self, out: &mut [u8]) -> Result<(), rand_core::Error> {
        self.fill_bytes(out);
        Ok(())
    }
}

impl CryptoRng for Drbg {}

fn hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".into();
    }
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    assert!(s.len() % 2 == 0, "odd number of hexadecimal digits");
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hexadecimal")).collect()
}

/// The answer to one request of the `sign` protocol for one parameter set's module.
macro_rules! sign_protocol {
    ($set:ident) => {
        |fields: &[&str]| -> String {
            use fips205::$set as p;
            match fields {
                ["S", seed, msg] => {
                    let seed: [u8; 48] = unhex(seed).try_into().expect("a 48-byte seed");
                    let msg = unhex(msg);
                    let mut rng = Drbg::new(&seed);
                    let Ok((pk, sk)) = p::KG::try_keygen_with_rng(&mut rng) else {
                        return "FAIL".into();
                    };
                    let Ok(sig) = sk.try_sign_with_rng(&mut rng, &msg, &[], true) else {
                        return "FAIL".into();
                    };
                    let sk = sk.into_bytes();
                    let pk = pk.into_bytes();
                    format!("OK {} {} {}", hex(&pk), hex(&sk), hex(&[&msg[..], &sig[..]].concat()))
                }
                ["V", pk, sm] => {
                    let sm = unhex(sm);
                    let Ok(pk) = <[u8; p::PK_LEN]>::try_from(unhex(pk)) else {
                        return "REJECT".into();
                    };
                    let Ok(pk) = p::PublicKey::try_from_bytes(pk) else {
                        return "REJECT".into();
                    };
                    if sm.len() < p::SIG_LEN {
                        return "REJECT".into();
                    }
                    let (msg, sig) = sm.split_at(sm.len() - p::SIG_LEN);
                    let sig: &[u8; p::SIG_LEN] = sig.try_into().expect("the signature's length");
                    if pk.verify(msg, sig, &[]) {
                        format!("ACCEPT {}", hex(msg))
                    } else {
                        "REJECT".into()
                    }
                }
                _ => panic!("unknown request {fields:?}"),
            }
        }
    };
}

fn hash(fields: &[&str]) -> String {
    let ["H", name, len, msg] = fields else { panic!("unknown request {fields:?}") };
    let msg = unhex(msg);
    let mut out = vec![0u8; len.parse().expect("an output length")];
    match *name {
        "SHA3_224" => libcrux_sha3::portable::sha224(&mut out, &msg),
        "SHA3_256" => libcrux_sha3::portable::sha256(&mut out, &msg),
        "SHA3_384" => libcrux_sha3::portable::sha384(&mut out, &msg),
        "SHA3_512" => libcrux_sha3::portable::sha512(&mut out, &msg),
        "SHAKE128" => libcrux_sha3::portable::shake128(&mut out, &msg),
        "SHAKE256" => libcrux_sha3::portable::shake256(&mut out, &msg),
        "SHA224" => <libcrux_sha2::Sha224 as Digest<28>>::hash(&mut out, &msg),
        "SHA256" => <libcrux_sha2::Sha256 as Digest<32>>::hash(&mut out, &msg),
        "SHA384" => <libcrux_sha2::Sha384 as Digest<48>>::hash(&mut out, &msg),
        "SHA512" => <libcrux_sha2::Sha512 as Digest<64>>::hash(&mut out, &msg),
        _ => panic!("unknown hash function {name}"),
    }
    hex(&out)
}

fn serve(answer: impl Fn(&[&str]) -> String) {
    let stdout = std::io::stdout();
    let mut out = stdout.lock();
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
        ["hash"] => serve(hash),
        ["sign", "SHAKE-128s"] => serve(sign_protocol!(slh_dsa_shake_128s)),
        ["sign", "SHAKE-128f"] => serve(sign_protocol!(slh_dsa_shake_128f)),
        ["sign", "SHAKE-192s"] => serve(sign_protocol!(slh_dsa_shake_192s)),
        ["sign", "SHAKE-192f"] => serve(sign_protocol!(slh_dsa_shake_192f)),
        ["sign", "SHAKE-256s"] => serve(sign_protocol!(slh_dsa_shake_256s)),
        ["sign", "SHAKE-256f"] => serve(sign_protocol!(slh_dsa_shake_256f)),
        ["sign", "SHA2-128s"] => serve(sign_protocol!(slh_dsa_sha2_128s)),
        ["sign", "SHA2-128f"] => serve(sign_protocol!(slh_dsa_sha2_128f)),
        ["sign", "SHA2-192s"] => serve(sign_protocol!(slh_dsa_sha2_192s)),
        ["sign", "SHA2-192f"] => serve(sign_protocol!(slh_dsa_sha2_192f)),
        ["sign", "SHA2-256s"] => serve(sign_protocol!(slh_dsa_sha2_256s)),
        ["sign", "SHA2-256f"] => serve(sign_protocol!(slh_dsa_sha2_256f)),
        _ => {
            eprintln!("usage: differential hash | differential sign SHAKE-128s|SHA2-128f|...");
            std::process::exit(2);
        }
    }
}
