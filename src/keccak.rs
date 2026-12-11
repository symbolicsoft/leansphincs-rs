use crate::hash::{Adrs, Hash};
use crate::params::{MESSAGE_LEN, N};

const RATE: usize = 136;
#[cfg(feature = "signing")]
const RATE_LANES: usize = RATE / 8;

#[cfg(feature = "signing")]
#[rustfmt::skip]
#[allow(clippy::unreadable_literal, reason = "standard 16-hex-digit Keccak round constant notation")]
const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

pub type State = [u64; 25];

#[inline(always)]
#[allow(
    clippy::inline_always,
    clippy::match_same_arms,
    clippy::unreadable_literal,
    reason = "inlined into keccak_f; listed in round order 0..24 to match Keccak.lean in 16-hex-digit notation"
)]
pub const fn keccak_rc(round: usize) -> u64 {
    match round {
        0 => 0x0000000000000001,
        1 => 0x0000000000008082,
        2 => 0x800000000000808a,
        3 => 0x8000000080008000,
        4 => 0x000000000000808b,
        5 => 0x0000000080000001,
        6 => 0x8000000080008081,
        7 => 0x8000000000008009,
        8 => 0x000000000000008a,
        9 => 0x0000000000000088,
        10 => 0x0000000080008009,
        11 => 0x000000008000000a,
        12 => 0x000000008000808b,
        13 => 0x800000000000008b,
        14 => 0x8000000000008089,
        15 => 0x8000000000008003,
        16 => 0x8000000000008002,
        17 => 0x8000000000000080,
        18 => 0x000000000000800a,
        19 => 0x800000008000000a,
        20 => 0x8000000080008081,
        21 => 0x8000000000008080,
        22 => 0x0000000080000001,
        23 => 0x8000000080008008,
        _ => 0,
    }
}

#[inline(always)]
#[allow(
    clippy::inline_always,
    clippy::manual_rotate,
    reason = "inlined into keccak_f; explicit shifts match Keccak.lean and stay in pure BinOp MIR for Anneal"
)]
pub const fn keccak_theta(s: State) -> State {
    let [
        s0,
        s1,
        s2,
        s3,
        s4,
        s5,
        s6,
        s7,
        s8,
        s9,
        s10,
        s11,
        s12,
        s13,
        s14,
        s15,
        s16,
        s17,
        s18,
        s19,
        s20,
        s21,
        s22,
        s23,
        s24,
    ] = s;

    let c0 = s0 ^ s5 ^ s10 ^ s15 ^ s20;
    let c1 = s1 ^ s6 ^ s11 ^ s16 ^ s21;
    let c2 = s2 ^ s7 ^ s12 ^ s17 ^ s22;
    let c3 = s3 ^ s8 ^ s13 ^ s18 ^ s23;
    let c4 = s4 ^ s9 ^ s14 ^ s19 ^ s24;

    let d0 = c4 ^ ((c1 << 1) | (c1 >> 63));
    let d1 = c0 ^ ((c2 << 1) | (c2 >> 63));
    let d2 = c1 ^ ((c3 << 1) | (c3 >> 63));
    let d3 = c2 ^ ((c4 << 1) | (c4 >> 63));
    let d4 = c3 ^ ((c0 << 1) | (c0 >> 63));

    [
        s0 ^ d0,
        s1 ^ d1,
        s2 ^ d2,
        s3 ^ d3,
        s4 ^ d4,
        s5 ^ d0,
        s6 ^ d1,
        s7 ^ d2,
        s8 ^ d3,
        s9 ^ d4,
        s10 ^ d0,
        s11 ^ d1,
        s12 ^ d2,
        s13 ^ d3,
        s14 ^ d4,
        s15 ^ d0,
        s16 ^ d1,
        s17 ^ d2,
        s18 ^ d3,
        s19 ^ d4,
        s20 ^ d0,
        s21 ^ d1,
        s22 ^ d2,
        s23 ^ d3,
        s24 ^ d4,
    ]
}

#[inline(always)]
#[allow(
    clippy::inline_always,
    clippy::manual_rotate,
    reason = "inlined into keccak_f; explicit shifts match Keccak.lean and stay in pure BinOp MIR for Anneal"
)]
pub const fn keccak_rho_pi(s: State) -> State {
    let [
        s0,
        s1,
        s2,
        s3,
        s4,
        s5,
        s6,
        s7,
        s8,
        s9,
        s10,
        s11,
        s12,
        s13,
        s14,
        s15,
        s16,
        s17,
        s18,
        s19,
        s20,
        s21,
        s22,
        s23,
        s24,
    ] = s;

    [
        s0,
        (s6 << 44) | (s6 >> 20),
        (s12 << 43) | (s12 >> 21),
        (s18 << 21) | (s18 >> 43),
        (s24 << 14) | (s24 >> 50),
        (s3 << 28) | (s3 >> 36),
        (s9 << 20) | (s9 >> 44),
        (s10 << 3) | (s10 >> 61),
        (s16 << 45) | (s16 >> 19),
        (s22 << 61) | (s22 >> 3),
        (s1 << 1) | (s1 >> 63),
        (s7 << 6) | (s7 >> 58),
        (s13 << 25) | (s13 >> 39),
        (s19 << 8) | (s19 >> 56),
        (s20 << 18) | (s20 >> 46),
        (s4 << 27) | (s4 >> 37),
        (s5 << 36) | (s5 >> 28),
        (s11 << 10) | (s11 >> 54),
        (s17 << 15) | (s17 >> 49),
        (s23 << 56) | (s23 >> 8),
        (s2 << 62) | (s2 >> 2),
        (s8 << 55) | (s8 >> 9),
        (s14 << 39) | (s14 >> 25),
        (s15 << 41) | (s15 >> 23),
        (s21 << 2) | (s21 >> 62),
    ]
}

#[inline(always)]
#[allow(
    clippy::inline_always,
    reason = "inlined into keccak_f to keep all 25 lanes in registers"
)]
pub const fn keccak_chi_iota(b: State, rc: u64) -> State {
    let [
        b0,
        b1,
        b2,
        b3,
        b4,
        b5,
        b6,
        b7,
        b8,
        b9,
        b10,
        b11,
        b12,
        b13,
        b14,
        b15,
        b16,
        b17,
        b18,
        b19,
        b20,
        b21,
        b22,
        b23,
        b24,
    ] = b;

    [
        (b0 ^ (!b1 & b2)) ^ rc,
        b1 ^ (!b2 & b3),
        b2 ^ (!b3 & b4),
        b3 ^ (!b4 & b0),
        b4 ^ (!b0 & b1),
        b5 ^ (!b6 & b7),
        b6 ^ (!b7 & b8),
        b7 ^ (!b8 & b9),
        b8 ^ (!b9 & b5),
        b9 ^ (!b5 & b6),
        b10 ^ (!b11 & b12),
        b11 ^ (!b12 & b13),
        b12 ^ (!b13 & b14),
        b13 ^ (!b14 & b10),
        b14 ^ (!b10 & b11),
        b15 ^ (!b16 & b17),
        b16 ^ (!b17 & b18),
        b17 ^ (!b18 & b19),
        b18 ^ (!b19 & b15),
        b19 ^ (!b15 & b16),
        b20 ^ (!b21 & b22),
        b21 ^ (!b22 & b23),
        b22 ^ (!b23 & b24),
        b23 ^ (!b24 & b20),
        b24 ^ (!b20 & b21),
    ]
}

#[inline(always)]
#[allow(
    clippy::inline_always,
    reason = "inlined into keccak_f to keep all 25 lanes in registers"
)]
pub const fn keccak_round(s: State, rc: u64) -> State {
    keccak_chi_iota(keccak_rho_pi(keccak_theta(s)), rc)
}

// Kept out-of-line with inlined round steps so all 25 lanes stay in registers across feature sets.
#[inline(never)]
pub const fn keccak_f(state: &mut State) {
    let mut s = *state;
    let mut round = 0;
    while round < 24 {
        s = keccak_round(s, keccak_rc(round));
        round += 1;
    }
    *state = s;
}

#[inline]
pub const fn xor_block(state: &mut [u64], block: &[u8]) {
    let mut i = 0;
    while i < 17 && i < state.len() && 8 * i + 7 < block.len() {
        let off = 8 * i;
        let lane = u64::from_le_bytes([
            block[off],
            block[off + 1],
            block[off + 2],
            block[off + 3],
            block[off + 4],
            block[off + 5],
            block[off + 6],
            block[off + 7],
        ]);
        state[i] ^= lane;
        i += 1;
    }
}

#[inline]
pub const fn squeeze_block_at(state: &[u64], out: &mut [u8], offset: usize) {
    if offset < out.len() {
        let avail = out.len() - offset;
        let mut i = 0;
        while i < RATE && i < avail && i / 8 < state.len() {
            let lane = state[i / 8];
            let shift = 8 * (i % 8);
            #[allow(clippy::cast_possible_truncation, reason = "extracting one byte from a 64-bit lane")]
            {
                out[offset + i] = (lane >> shift) as u8;
            }
            i += 1;
        }
    }
}

#[inline]
const fn copy_into(dst: &mut [u8], offset: usize, src: &[u8]) {
    if offset <= dst.len() {
        let avail = dst.len() - offset;
        let mut i = 0;
        while i < src.len() && i < avail {
            dst[offset + i] = src[i];
            i += 1;
        }
    }
}

pub struct Sponge {
    state: State,
    block: [u8; RATE],
    at: usize,
}

impl Sponge {
    pub const fn new() -> Self {
        Self {
            state: [0; 25],
            block: [0; RATE],
            at: 0,
        }
    }

    pub const fn absorb(&mut self, data: &[u8]) {
        let mut i = 0;
        while i < data.len() {
            if self.at >= RATE {
                self.at = 0;
            }
            self.block[self.at] = data[i];
            self.at += 1;
            if self.at == RATE {
                xor_block(&mut self.state, &self.block);
                keccak_f(&mut self.state);
                self.at = 0;
            }
            i += 1;
        }
    }

    #[cfg_attr(
        not(feature = "signing"),
        allow(
            clippy::missing_const_for_fn,
            reason = "calls zeroize when signing feature is enabled"
        )
    )]
    pub fn finalize(mut self, suffix: u8, out: &mut [u8]) {
        if self.at >= RATE {
            self.at = 0;
        }
        let mut i = self.at;
        while i < RATE {
            self.block[i] = 0;
            i += 1;
        }
        self.block[self.at] ^= suffix;
        self.block[RATE - 1] ^= 0x80;
        xor_block(&mut self.state, &self.block);
        let mut offset = 0;
        while offset < out.len() {
            keccak_f(&mut self.state);
            squeeze_block_at(&self.state, out, offset);
            if out.len() - offset <= RATE {
                break;
            }
            offset += RATE;
        }
        // The seed passes through here and Keccak-f is invertible; wipe both buffers.
        #[cfg(feature = "signing")]
        {
            zeroize::Zeroize::zeroize(&mut self.block);
            zeroize::Zeroize::zeroize(&mut self.state);
        }
    }
}

// Out-of-line so the rare multi-block path does not bloat single-block callers.
#[inline(never)]
fn keccak256_th_slow(p: &Hash, adrs: &Adrs, x: &[u8]) -> Hash {
    let mut sponge = Sponge::new();
    sponge.absorb(p);
    sponge.absorb(adrs);
    sponge.absorb(x);
    let mut out = [0_u8; N];
    sponge.finalize(0x01, &mut out);
    out
}

#[inline]
pub fn keccak256_th(p: &Hash, adrs: &Adrs, x: &[u8]) -> Hash {
    if x.len() < RATE - N - 22 {
        let mut block = [0_u8; RATE];
        copy_into(&mut block, 0, p);
        copy_into(&mut block, N, adrs);
        copy_into(&mut block, N + 22, x);
        block[N + 22 + x.len()] = 0x01;
        block[RATE - 1] |= 0x80;
        let mut state: State = [0; 25];
        xor_block(&mut state, &block);
        keccak_f(&mut state);
        let mut out = [0_u8; N];
        squeeze_block_at(&state, &mut out, 0);
        out
    } else {
        keccak256_th_slow(p, adrs, x)
    }
}

#[inline]
pub const fn keccak256_encoding(p: &Hash, adrs: &Adrs, m: &Hash, counter: [u8; 4]) -> Hash {
    let mut block = [0_u8; RATE];
    copy_into(&mut block, 0, p);
    copy_into(&mut block, N, adrs);
    copy_into(&mut block, N + 22, m);
    copy_into(&mut block, N + 22 + N, &counter);
    block[N + 22 + N + 4] = 0x01;
    block[RATE - 1] |= 0x80;
    let mut state: State = [0; 25];
    xor_block(&mut state, &block);
    keccak_f(&mut state);
    let mut out = [0_u8; N];
    squeeze_block_at(&state, &mut out, 0);
    out
}

#[inline]
pub const fn keccak256_digest(r: &Hash, p: &Hash, root: &Hash, frame: &[u8; 42], m: &[u8; MESSAGE_LEN]) -> [u8; 24] {
    let mut block = [0_u8; RATE];
    copy_into(&mut block, 0, r);
    copy_into(&mut block, N, p);
    copy_into(&mut block, 2 * N, root);
    copy_into(&mut block, 3 * N, frame);
    copy_into(&mut block, 3 * N + 42, m);
    block[3 * N + 42 + MESSAGE_LEN] = 0x01;
    block[RATE - 1] |= 0x80;
    let mut state: State = [0; 25];
    xor_block(&mut state, &block);
    keccak_f(&mut state);
    let mut out = [0_u8; 24];
    squeeze_block_at(&state, &mut out, 0);
    out
}

#[cfg(feature = "signing")]
pub fn keccak256_prf(prf: &[u8; 32], p: &Hash, frame: &[u8; 42], m: &[u8; MESSAGE_LEN]) -> Hash {
    let mut sponge = Sponge::new();
    sponge.absorb(prf);
    sponge.absorb(p);
    sponge.absorb(frame);
    sponge.absorb(m);
    let mut out = [0_u8; N];
    sponge.finalize(0x01, &mut out);
    out
}

#[cfg(feature = "signing")]
pub fn shake256_3(a: &[u8], b: &[u8], c: &[u8], out: &mut [u8]) {
    let mut sponge = Sponge::new();
    sponge.absorb(a);
    sponge.absorb(b);
    sponge.absorb(c);
    sponge.finalize(0x1f, out);
}

#[cfg(feature = "signing")]
pub fn shake256_keys(tag: &[u8; 11], b: u8, adrs: &Adrs, seed: &[u8; 32], out: &mut [u8]) {
    let mut sponge = Sponge::new();
    sponge.absorb(tag);
    sponge.absorb(&[0; 6]);
    sponge.absorb(&[b]);
    sponge.absorb(adrs);
    sponge.absorb(seed);
    sponge.finalize(0x1f, out);
}

// Width >= 4 prevents LLVM from unrolling `0..W` before auto-vectorizing `keccak_f_batch`.
#[cfg(feature = "signing")]
pub const BATCH: usize = 8;

// Transposed as `[[u64; W]; 25]` so LLVM auto-vectorizes the inner `0..W` loop.
#[cfg(feature = "signing")]
#[inline(never)]
fn keccak_f_batch<const W: usize>(states: &mut [[u64; W]; 25]) {
    for &rc in &RC {
        for k in 0..W {
            let c0 = states[0][k] ^ states[5][k] ^ states[10][k] ^ states[15][k] ^ states[20][k];
            let c1 = states[1][k] ^ states[6][k] ^ states[11][k] ^ states[16][k] ^ states[21][k];
            let c2 = states[2][k] ^ states[7][k] ^ states[12][k] ^ states[17][k] ^ states[22][k];
            let c3 = states[3][k] ^ states[8][k] ^ states[13][k] ^ states[18][k] ^ states[23][k];
            let c4 = states[4][k] ^ states[9][k] ^ states[14][k] ^ states[19][k] ^ states[24][k];

            let d0 = c4 ^ c1.rotate_left(1);
            let d1 = c0 ^ c2.rotate_left(1);
            let d2 = c1 ^ c3.rotate_left(1);
            let d3 = c2 ^ c4.rotate_left(1);
            let d4 = c3 ^ c0.rotate_left(1);

            let b0 = states[0][k] ^ d0;
            let b1 = (states[6][k] ^ d1).rotate_left(44);
            let b2 = (states[12][k] ^ d2).rotate_left(43);
            let b3 = (states[18][k] ^ d3).rotate_left(21);
            let b4 = (states[24][k] ^ d4).rotate_left(14);

            let b5 = (states[3][k] ^ d3).rotate_left(28);
            let b6 = (states[9][k] ^ d4).rotate_left(20);
            let b7 = (states[10][k] ^ d0).rotate_left(3);
            let b8 = (states[16][k] ^ d1).rotate_left(45);
            let b9 = (states[22][k] ^ d2).rotate_left(61);

            let b10 = (states[1][k] ^ d1).rotate_left(1);
            let b11 = (states[7][k] ^ d2).rotate_left(6);
            let b12 = (states[13][k] ^ d3).rotate_left(25);
            let b13 = (states[19][k] ^ d4).rotate_left(8);
            let b14 = (states[20][k] ^ d0).rotate_left(18);

            let b15 = (states[4][k] ^ d4).rotate_left(27);
            let b16 = (states[5][k] ^ d0).rotate_left(36);
            let b17 = (states[11][k] ^ d1).rotate_left(10);
            let b18 = (states[17][k] ^ d2).rotate_left(15);
            let b19 = (states[23][k] ^ d3).rotate_left(56);

            let b20 = (states[2][k] ^ d2).rotate_left(62);
            let b21 = (states[8][k] ^ d3).rotate_left(55);
            let b22 = (states[14][k] ^ d4).rotate_left(39);
            let b23 = (states[15][k] ^ d0).rotate_left(41);
            let b24 = (states[21][k] ^ d1).rotate_left(2);

            states[0][k] = (b0 ^ (!b1 & b2)) ^ rc;
            states[1][k] = b1 ^ (!b2 & b3);
            states[2][k] = b2 ^ (!b3 & b4);
            states[3][k] = b3 ^ (!b4 & b0);
            states[4][k] = b4 ^ (!b0 & b1);

            states[5][k] = b5 ^ (!b6 & b7);
            states[6][k] = b6 ^ (!b7 & b8);
            states[7][k] = b7 ^ (!b8 & b9);
            states[8][k] = b8 ^ (!b9 & b5);
            states[9][k] = b9 ^ (!b5 & b6);

            states[10][k] = b10 ^ (!b11 & b12);
            states[11][k] = b11 ^ (!b12 & b13);
            states[12][k] = b12 ^ (!b13 & b14);
            states[13][k] = b13 ^ (!b14 & b10);
            states[14][k] = b14 ^ (!b10 & b11);

            states[15][k] = b15 ^ (!b16 & b17);
            states[16][k] = b16 ^ (!b17 & b18);
            states[17][k] = b17 ^ (!b18 & b19);
            states[18][k] = b18 ^ (!b19 & b15);
            states[19][k] = b19 ^ (!b15 & b16);

            states[20][k] = b20 ^ (!b21 & b22);
            states[21][k] = b21 ^ (!b22 & b23);
            states[22][k] = b22 ^ (!b23 & b24);
            states[23][k] = b23 ^ (!b24 & b20);
            states[24][k] = b24 ^ (!b20 & b21);
        }
    }
}

#[cfg(feature = "signing")]
#[inline]
pub fn keccak256_batch3<const W: usize, const A: usize, const B: usize, const C: usize, const L: usize>(
    a: &[u8; A],
    b: &[[u8; B]; W],
    c: &[[u8; C]; W],
) -> [[u8; L]; W] {
    const { assert!(A + B + C < RATE && L <= 32) };
    let shared_lanes = const { A / 8 };
    let used_lanes = const { (A + B + C + 1).div_ceil(8) };

    let mut block = [0; RATE];
    block[..A].copy_from_slice(a);
    block[A + B + C] = 0x01;
    block[RATE - 1] |= 0x80;

    let mut states = [[0; W]; 25];
    for (lane, chunk) in states[..shared_lanes].iter_mut().zip(block.as_chunks::<8>().0) {
        *lane = [u64::from_le_bytes(*chunk); W];
    }
    if used_lanes < RATE_LANES {
        states[RATE_LANES - 1] = [0x80_u64 << 56; W];
    }
    for k in 0..W {
        block[A..A + B].copy_from_slice(&b[k]);
        block[A + B..A + B + C].copy_from_slice(&c[k]);
        let chunks = block.as_chunks::<8>().0;
        for (lane, chunk) in states[shared_lanes..used_lanes]
            .iter_mut()
            .zip(&chunks[shared_lanes..used_lanes])
        {
            lane[k] = u64::from_le_bytes(*chunk);
        }
    }
    keccak_f_batch(&mut states);
    let mut outs = [[0; L]; W];
    for (k, out) in outs.iter_mut().enumerate() {
        let (chunks, rem) = out.as_chunks_mut::<8>();
        for (lane_idx, chunk) in chunks.iter_mut().enumerate() {
            *chunk = states[lane_idx][k].to_le_bytes();
        }
        if !rem.is_empty() {
            rem.copy_from_slice(&states[chunks.len()][k].to_le_bytes()[..rem.len()]);
        }
    }
    outs
}

#[cfg(test)]
mod tests {
    use core::array;

    use super::*;

    fn keccak256<const L: usize>(parts: &[&[u8]]) -> [u8; L] {
        let mut sponge = Sponge::new();
        for part in parts {
            sponge.absorb(part);
        }
        let mut out = [0; L];
        sponge.finalize(0x01, &mut out);
        out
    }

    fn shake256(parts: &[&[u8]], out: &mut [u8]) {
        let mut sponge = Sponge::new();
        for part in parts {
            sponge.absorb(part);
        }
        sponge.finalize(0x1f, out);
    }

    #[allow(clippy::cast_possible_truncation, reason = "modulo 256")]
    fn ramp<const L: usize>() -> [u8; L] {
        array::from_fn(|i| i as u8)
    }

    fn hex<const L: usize>(digits: &str) -> [u8; L] {
        array::from_fn(|i| u8::from_str_radix(&digits[2 * i..2 * i + 2], 16).unwrap())
    }

    #[test]
    fn keccak256_known_answers() {
        let answers: [(&[u8], &str); 6] = [
            (b"", "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"),
            (
                b"abc",
                "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45",
            ),
            (
                &ramp::<135>(),
                "cbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62",
            ),
            (
                &ramp::<136>(),
                "7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e",
            ),
            (
                &ramp::<137>(),
                "ac73d4fae68b8453f764007c1a20ce95994187861f0c3227a3a8e99a73a3b1db",
            ),
            (
                &ramp::<300>(),
                "a679e749a6af300c36e7ff2255d220864eab27b382f9cfdc5aa4d13563ba36ff",
            ),
        ];
        for (message, answer) in answers {
            assert_eq!(keccak256::<32>(&[message]), hex(answer), "{} bytes", message.len());
        }
    }

    #[test]
    fn shake256_known_answers() {
        let mut out = [0; 32];
        shake256(&[b""], &mut out);
        assert_eq!(
            out,
            hex("46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f")
        );
        let mut out = [0; 648];
        shake256(&[&ramp::<72>()], &mut out);
        assert_eq!(
            out[..32],
            hex::<32>("2bb9aade91b40cfced14ad1fd7e26aa839b5140227fad20311d24db1578a8a55")
        );
        assert_eq!(
            out[616..],
            hex::<32>("18fab2ac4e1d31ffa840a48ac0088e08558968a0f5590ae073033c43f8b5c9e2")
        );
    }

    #[test]
    fn parts_are_concatenated() {
        let message = ramp::<300>();
        let whole: [u8; 32] = keccak256(&[&message]);
        for cuts in [[0, 0, 300], [1, 136, 137], [135, 136, 272], [100, 100, 299]] {
            let [a, b, c] = cuts;
            let parts = [&message[..a], &message[a..b], &message[b..c], &message[c..]];
            assert_eq!(keccak256(&parts), whole, "{cuts:?}");
        }
    }

    #[test]
    fn a_prefix_of_the_output_is_the_output_of_a_shorter_read() {
        let whole: [u8; 32] = keccak256(&[b"abc"]);
        assert_eq!(keccak256::<18>(&[b"abc"]), whole[..18]);
    }

    #[test]
    fn specialized_keccak256_matches_sponge() {
        let p = ramp::<N>();
        let adrs = ramp::<22>();
        let m = ramp::<N>();
        let r = ramp::<N>();
        let root = ramp::<N>();
        let frame = ramp::<42>();
        let msg = ramp::<MESSAGE_LEN>();
        let counter = [1, 2, 3, 4];
        assert_eq!(
            keccak256_th(&p, &adrs, &ramp::<18>()),
            keccak256::<N>(&[&p, &adrs, &ramp::<18>()])
        );
        assert_eq!(
            keccak256_th(&p, &adrs, &ramp::<95>()),
            keccak256::<N>(&[&p, &adrs, &ramp::<95>()])
        );
        assert_eq!(
            keccak256_th(&p, &adrs, &ramp::<96>()),
            keccak256::<N>(&[&p, &adrs, &ramp::<96>()])
        );
        assert_eq!(
            keccak256_th(&p, &adrs, &ramp::<648>()),
            keccak256::<N>(&[&p, &adrs, &ramp::<648>()])
        );
        assert_eq!(
            keccak256_encoding(&p, &adrs, &m, counter),
            keccak256::<N>(&[&p, &adrs, &m, &counter])
        );
        assert_eq!(
            keccak256_digest(&r, &p, &root, &frame, &msg),
            keccak256::<24>(&[&r, &p, &root, &frame, &msg])
        );
    }

    #[cfg(feature = "signing")]
    #[test]
    fn batched_keccak256_matches_scalar() {
        fn check<const W: usize, const A: usize, const B: usize, const C: usize>() {
            #[allow(clippy::cast_possible_truncation, reason = "test pattern modulo 256")]
            let a: [u8; A] = array::from_fn(|i| i as u8);
            let b: [[u8; B]; W] = array::from_fn(|k| {
                #[allow(clippy::cast_possible_truncation, reason = "test pattern modulo 256")]
                array::from_fn(|i| (i + 19 * k + 3) as u8)
            });
            let c: [[u8; C]; W] = array::from_fn(|k| {
                #[allow(clippy::cast_possible_truncation, reason = "test pattern modulo 256")]
                array::from_fn(|i| (i + 37 * k + 7) as u8)
            });
            let batched: [[u8; 18]; W] = keccak256_batch3(&a, &b, &c);
            for k in 0..W {
                assert_eq!(batched[k], keccak256::<18>(&[&a, &b[k], &c[k]]), "W={W}, k={k}");
            }
        }
        check::<2, 18, 22, 18>();
        check::<2, 58, 0, 4>();
        check::<2, 18, 22, 36>();
        check::<2, 18, 22, 95>();
        check::<4, 18, 22, 18>();
        check::<8, 18, 22, 18>();
        check::<8, 58, 0, 4>();
        check::<8, 18, 22, 36>();
        check::<8, 18, 22, 95>();
        // Multiples of 8 so the `0x01` padding byte opens a new lane.
        check::<8, 18, 22, 8>();
        check::<8, 16, 0, 0>();
    }
}
