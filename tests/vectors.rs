#![allow(clippy::cast_possible_truncation, reason = "values are strictly below 256")]

use std::array;

use leansphincs::{Error, MESSAGE_LEN, PUBLIC_KEY_LEN, SIGNATURE_LEN, VerifyingKey};

#[cfg(feature = "signing")]
fn seed() -> [u8; 32] {
    array::from_fn(|i| 0x80 + i as u8)
}

fn message() -> [u8; MESSAGE_LEN] {
    array::from_fn(|i| 0xa0 + i as u8)
}

fn hex<const L: usize>(text: &str) -> [u8; L] {
    let digits: Vec<u32> = text.chars().filter_map(|c| c.to_digit(16)).collect();
    assert_eq!(digits.len(), 2 * L);
    array::from_fn(|i| (digits[2 * i] << 4 | digits[2 * i + 1]) as u8)
}

fn key(text: &str) -> VerifyingKey {
    VerifyingKey::from_bytes(&hex(text))
}

const PUBLIC_KEY: &str = "44912ee3d24337b15f6a4a72f5a7660a52498f47d487be44cb276ae40de787f98b48a2d3";
const SIGNATURE: &str = include_str!("vectors/signature.hex");

const HIGH_PUBLIC_KEY: &str = "000102030405060708090a0b0c0d0e0f1011e9420a352a0da6382be6bac07d089075f591";
const HIGH_SIGNATURE: &str = include_str!("vectors/high_signature.hex");

#[test]
fn accepts_the_signature_of_the_specification() {
    let (key, signature) = (key(PUBLIC_KEY), hex(SIGNATURE));
    assert_eq!(key.verify(&message(), &signature), Ok(()));

    let mut reversed = message();
    reversed.reverse();
    assert_eq!(key.verify(&reversed, &signature), Err(Error::InvalidSignature));
}

#[test]
fn accepts_a_signature_at_the_last_leaf() {
    assert_eq!(key(HIGH_PUBLIC_KEY).verify(&message(), &hex(HIGH_SIGNATURE)), Ok(()));
}

#[test]
fn rejects_digits_of_another_sum() {
    let mut signature: [u8; SIGNATURE_LEN] = hex(HIGH_SIGNATURE);
    let wots: [u8; 652] = hex(include_str!("vectors/sum341_wots.hex"));
    let layer1 = 18 + 16 * 11 * 18 + (652 + 5 * 18);
    signature[layer1..layer1 + 652].copy_from_slice(&wots);
    assert_eq!(
        key(HIGH_PUBLIC_KEY).verify(&message(), &signature),
        Err(Error::InvalidSignature)
    );
}

#[test]
fn rejects_a_root_that_is_one_bit_away() {
    let mut bytes: [u8; PUBLIC_KEY_LEN] = hex(HIGH_PUBLIC_KEY);
    bytes[PUBLIC_KEY_LEN - 1] ^= 1;
    let signature = hex(include_str!("vectors/root_bit_signature.hex"));
    assert_eq!(
        VerifyingKey::from_bytes(&bytes).verify(&message(), &signature),
        Err(Error::InvalidSignature)
    );
}

#[test]
fn rejects_a_flipped_bit_anywhere() {
    fn accepts(
        public_key: &[u8; PUBLIC_KEY_LEN],
        message: &[u8; MESSAGE_LEN],
        signature: &[u8; SIGNATURE_LEN],
    ) -> bool {
        VerifyingKey::from_bytes(public_key).verify(message, signature).is_ok()
    }
    let (public_key, message, signature) = (hex(PUBLIC_KEY), message(), hex(SIGNATURE));
    assert!(accepts(&public_key, &message, &signature));
    for i in 0..SIGNATURE_LEN {
        let mut signature = signature;
        signature[i] ^= 1 << (i % 8);
        assert!(!accepts(&public_key, &message, &signature), "byte {i} of the signature");
    }
    for i in 0..MESSAGE_LEN {
        let mut message = message;
        message[i] ^= 1 << (i % 8);
        assert!(!accepts(&public_key, &message, &signature), "byte {i} of the message");
    }
    for i in 0..PUBLIC_KEY_LEN {
        let mut public_key = public_key;
        public_key[i] ^= 1 << (i % 8);
        assert!(!accepts(&public_key, &message, &signature), "byte {i} of the key");
    }
}

#[test]
fn a_key_is_its_bytes() {
    let bytes = hex(PUBLIC_KEY);
    assert_eq!(VerifyingKey::from_bytes(&bytes).to_bytes(), bytes);
}

#[cfg(feature = "signing")]
mod signing {
    use super::*;
    use leansphincs::{Profile, SigningKey};

    #[test]
    fn makes_the_key_and_the_signature_of_the_specification() {
        let key = SigningKey::from_seed(&seed(), Profile::Standard);
        assert_eq!(key.verifying_key().to_bytes(), hex(PUBLIC_KEY));
        assert_eq!(key.sign(&message()), Ok(hex(SIGNATURE)));
    }

    // 994-step search from `evm/sphincs.py`: exercises multi-byte carry and rejects leaf 2^10.
    #[test]
    fn searches_for_the_randomizer_as_the_reference() {
        let key = SigningKey::from_seed(&seed(), Profile::Standard);
        let mut message = [0; MESSAGE_LEN];
        message[32..].copy_from_slice(&[0x00, 0x03, 0x48, 0x55]);
        let signature = key.sign(&message).unwrap();
        assert_eq!(signature[..18], hex::<18>("9498e9f9b04ab7537b88c0970ef14da703a2"));
        assert_eq!(key.verifying_key().verify(&message, &signature), Ok(()));
    }

    #[test]
    #[ignore = "slow: it makes a key of the automated profile"]
    fn makes_the_key_and_the_signature_of_the_reference_for_the_automated_profile() {
        let key = SigningKey::from_seed(&seed(), Profile::Automated);
        let public_key = "9c99d534eebe14f9440fb164ff8dd2d28bcaab5617f808351795000810094d0382acefdd";
        assert_eq!(key.verifying_key().to_bytes(), hex(public_key));
        let signature = key.sign(&message()).unwrap();
        assert_eq!(signature, hex(include_str!("vectors/automated_signature.hex")));
        assert_eq!(key.verifying_key().verify(&message(), &signature), Ok(()));
    }

    #[test]
    fn signs_what_it_verifies() {
        let key = SigningKey::from_seed(&[0; 32], Profile::Standard);
        let public_key = key.verifying_key();
        let messages: [[u8; MESSAGE_LEN]; 4] = array::from_fn(|i| [i as u8; MESSAGE_LEN]);
        let signatures = messages.map(|message| key.sign(&message).unwrap());
        for (i, message) in messages.iter().enumerate() {
            for (j, signature) in signatures.iter().enumerate() {
                assert_eq!(public_key.verify(message, signature).is_ok(), i == j);
            }
        }
        assert_eq!(key.sign(&messages[0]).unwrap(), signatures[0]);
        let other = SigningKey::from_seed(&[1; 32], Profile::Standard).verifying_key();
        assert!(other.verify(&messages[0], &signatures[0]).is_err());
    }

    #[test]
    fn shows_no_secret() {
        let key = SigningKey::from_seed(&[0x5a; 32], Profile::Standard);
        let shown = format!("{key:?}");
        assert!(shown.contains("verifying_key") && !shown.contains("seed") && !shown.contains("90, 90, 90"));
    }
}
