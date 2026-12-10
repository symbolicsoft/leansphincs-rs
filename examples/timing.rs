#![allow(
    clippy::print_stdout,
    clippy::unwrap_used,
    reason = "benchmark example prints timings and panics on unexpected failures"
)]

use std::time::Instant;

use leansphincs::{Profile, SigningKey};

fn main() {
    let automated = std::env::args().any(|argument| argument == "automated");
    let profile = if automated {
        Profile::Automated
    } else {
        Profile::Standard
    };

    let start = Instant::now();
    let key = SigningKey::from_seed(&[7; 32], profile);
    println!("key generation, {profile:?}: {:.2?}", start.elapsed());

    let count = 100;
    let messages: Vec<[u8; 36]> = (0..count).map(|i| [i; 36]).collect();
    let count = u32::from(count);

    let start = Instant::now();
    let signatures: Vec<_> = messages.iter().map(|message| key.sign(message).unwrap()).collect();
    println!("signing: {:.2?}", start.elapsed() / count);

    let public_key = key.verifying_key();
    let start = Instant::now();
    for (message, signature) in messages.iter().zip(&signatures) {
        public_key.verify(message, signature).unwrap();
    }
    println!("verification: {:.2?}", start.elapsed() / count);
}
