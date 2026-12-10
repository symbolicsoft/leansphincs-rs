//! Line-oriented hex oracle for differential fuzzing against `ethereum/lean-sphincs`.
//!
//! Reads commands from stdin and writes one response line per command to stdout:
//! - `keygen <standard|automated> <64-hex-seed>` -> `<id> <72-hex-pk>` (requires `signing`)
//! - `sign <id> <72-hex-msg>` -> `ok <11292-hex-sig>` | `err` (requires `signing`)
//! - `verify <72-hex-pk> <72-hex-msg> <11292-hex-sig>` -> `ok` | `err`
//! - `clear` -> `ok` (requires `signing`)
//! - `quit` -> exits cleanly

use std::io::{self, BufRead, BufWriter, Write};
use std::process::ExitCode;

use leansphincs::{MESSAGE_LEN, PUBLIC_KEY_LEN, SIGNATURE_LEN, VerifyingKey};
#[cfg(feature = "signing")]
use leansphincs::{Profile, SEED_LEN, SigningKey};

fn decode_hex<const N: usize>(text: &str) -> Result<[u8; N], String> {
    let bytes = text.as_bytes();
    if bytes.len() != 2 * N {
        return Err(format!("expected {} hex chars, got {}", 2 * N, bytes.len()));
    }
    let nibble = |b: u8| -> Result<u8, String> {
        match b {
            b'0'..=b'9' => Ok(b - b'0'),
            b'a'..=b'f' => Ok(b - b'a' + 10),
            b'A'..=b'F' => Ok(b - b'A' + 10),
            _ => Err(format!("invalid hex byte: {b:#04x}")),
        }
    };
    let mut out = [0u8; N];
    for (dst, pair) in out.iter_mut().zip(bytes.as_chunks::<2>().0) {
        *dst = (nibble(pair[0])? << 4) | nibble(pair[1])?;
    }
    Ok(out)
}

#[cfg(feature = "signing")]
fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        out.push(char::from(HEX[usize::from(byte >> 4)]));
        out.push(char::from(HEX[usize::from(byte & 0x0f)]));
    }
    out
}

fn next_arg<'a>(parts: &mut impl Iterator<Item = &'a str>, name: &str) -> Result<&'a str, String> {
    parts.next().ok_or_else(|| format!("missing argument: {name}"))
}

fn ensure_no_extra_args<'a>(parts: &mut impl Iterator<Item = &'a str>) -> Result<(), String> {
    parts
        .next()
        .map_or(Ok(()), |extra| Err(format!("unexpected trailing argument: {extra}")))
}

fn run() -> Result<(), String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = BufWriter::new(stdout.lock());
    #[cfg(feature = "signing")]
    let mut keys: Vec<SigningKey> = Vec::new();

    for line in stdin.lock().lines() {
        let line = line.map_err(|err| format!("failed to read stdin: {err}"))?;
        let mut parts = line.split_whitespace();
        let Some(cmd) = parts.next() else {
            continue;
        };

        match cmd {
            #[cfg(feature = "signing")]
            "keygen" => {
                let profile_str = next_arg(&mut parts, "profile")?;
                let seed_hex = next_arg(&mut parts, "seed")?;
                ensure_no_extra_args(&mut parts)?;
                let profile = match profile_str {
                    "standard" => Profile::Standard,
                    "automated" => Profile::Automated,
                    other => return Err(format!("unknown profile: {other}")),
                };
                let seed: [u8; SEED_LEN] = decode_hex(seed_hex)?;
                let key = SigningKey::from_seed(&seed, profile);
                if key.profile() != profile {
                    return Err(format!(
                        "profile mismatch: expected {profile:?}, got {:?}",
                        key.profile()
                    ));
                }
                let pk = key.verifying_key().to_bytes();
                let id = keys.len();
                keys.push(key);
                writeln!(out, "{id} {}", encode_hex(&pk)).map_err(|err| format!("write error: {err}"))?;
            }
            #[cfg(feature = "signing")]
            "sign" => {
                let id_str = next_arg(&mut parts, "key_id")?;
                let msg_hex = next_arg(&mut parts, "message")?;
                ensure_no_extra_args(&mut parts)?;
                let id: usize = id_str
                    .parse()
                    .map_err(|err| format!("invalid key_id {id_str:?}: {err}"))?;
                let key = keys.get(id).ok_or_else(|| format!("unknown key_id: {id}"))?;
                let msg: [u8; MESSAGE_LEN] = decode_hex(msg_hex)?;
                match key.sign(&msg) {
                    Ok(sig) => writeln!(out, "ok {}", encode_hex(&sig)),
                    Err(_) => writeln!(out, "err"),
                }
                .map_err(|err| format!("write error: {err}"))?;
            }
            #[cfg(feature = "signing")]
            "clear" => {
                ensure_no_extra_args(&mut parts)?;
                keys.clear();
                writeln!(out, "ok").map_err(|err| format!("write error: {err}"))?;
            }
            "verify" => {
                let pk_hex = next_arg(&mut parts, "public_key")?;
                let msg_hex = next_arg(&mut parts, "message")?;
                let sig_hex = next_arg(&mut parts, "signature")?;
                ensure_no_extra_args(&mut parts)?;
                let pk: [u8; PUBLIC_KEY_LEN] = decode_hex(pk_hex)?;
                let msg: [u8; MESSAGE_LEN] = decode_hex(msg_hex)?;
                let sig: [u8; SIGNATURE_LEN] = decode_hex(sig_hex)?;
                let vk = VerifyingKey::from_bytes(&pk);
                if vk.to_bytes() != pk {
                    return Err("VerifyingKey::to_bytes roundtrip failed".to_owned());
                }
                let status = if vk.verify(&msg, &sig).is_ok() { "ok" } else { "err" };
                writeln!(out, "{status}").map_err(|err| format!("write error: {err}"))?;
            }
            "quit" => {
                ensure_no_extra_args(&mut parts)?;
                break;
            }
            other => return Err(format!("unsupported command: {other}")),
        }
        out.flush().map_err(|err| format!("flush error: {err}"))?;
    }

    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("leansphincs-diff error: {err}");
            ExitCode::FAILURE
        }
    }
}
