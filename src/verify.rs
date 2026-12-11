use crate::Error;
use crate::hash::{CHAIN, ENCODING, FORS_ROOTS, FORS_TREE, Hash, Position, TREE, WOTS_PK, adrs, th};
use crate::keccak::{keccak256_digest, keccak256_encoding};
use crate::params::{
    A, FORS_LEN, FRAME, K, LAYERS, MESSAGE_LEN, N, OPENING_LEN, PUBLIC_KEY_LEN, SIGNATURE_LEN, T, V, W, WOTS_LEN,
};

pub const fn read_hash(bytes: &[u8], offset: usize) -> Hash {
    if offset <= bytes.len() && bytes.len() - offset >= N {
        [
            bytes[offset],
            bytes[offset + 1],
            bytes[offset + 2],
            bytes[offset + 3],
            bytes[offset + 4],
            bytes[offset + 5],
            bytes[offset + 6],
            bytes[offset + 7],
            bytes[offset + 8],
            bytes[offset + 9],
            bytes[offset + 10],
            bytes[offset + 11],
            bytes[offset + 12],
            bytes[offset + 13],
            bytes[offset + 14],
            bytes[offset + 15],
            bytes[offset + 16],
            bytes[offset + 17],
        ]
    } else {
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    }
}

pub const fn write_hash(dst: &mut [u8], offset: usize, h: &Hash) {
    if offset <= dst.len() && dst.len() - offset >= N {
        let raw = *h;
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
        ] = raw;
        dst[offset] = b0;
        dst[offset + 1] = b1;
        dst[offset + 2] = b2;
        dst[offset + 3] = b3;
        dst[offset + 4] = b4;
        dst[offset + 5] = b5;
        dst[offset + 6] = b6;
        dst[offset + 7] = b7;
        dst[offset + 8] = b8;
        dst[offset + 9] = b9;
        dst[offset + 10] = b10;
        dst[offset + 11] = b11;
        dst[offset + 12] = b12;
        dst[offset + 13] = b13;
        dst[offset + 14] = b14;
        dst[offset + 15] = b15;
        dst[offset + 16] = b16;
        dst[offset + 17] = b17;
    }
}

pub const fn concat_hashes(left: Hash, right: Hash) -> [u8; 2 * N] {
    let [
        l0,
        l1,
        l2,
        l3,
        l4,
        l5,
        l6,
        l7,
        l8,
        l9,
        l10,
        l11,
        l12,
        l13,
        l14,
        l15,
        l16,
        l17,
    ] = left;
    let [
        r0,
        r1,
        r2,
        r3,
        r4,
        r5,
        r6,
        r7,
        r8,
        r9,
        r10,
        r11,
        r12,
        r13,
        r14,
        r15,
        r16,
        r17,
    ] = right;
    [
        l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, r0, r1, r2, r3, r4, r5, r6, r7,
        r8, r9, r10, r11, r12, r13, r14, r15, r16, r17,
    ]
}

pub const fn hashes_eq(a: Hash, b: Hash) -> bool {
    let [
        a0,
        a1,
        a2,
        a3,
        a4,
        a5,
        a6,
        a7,
        a8,
        a9,
        a10,
        a11,
        a12,
        a13,
        a14,
        a15,
        a16,
        a17,
    ] = a;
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
    ] = b;
    ((a0 ^ b0)
        | (a1 ^ b1)
        | (a2 ^ b2)
        | (a3 ^ b3)
        | (a4 ^ b4)
        | (a5 ^ b5)
        | (a6 ^ b6)
        | (a7 ^ b7)
        | (a8 ^ b8)
        | (a9 ^ b9)
        | (a10 ^ b10)
        | (a11 ^ b11)
        | (a12 ^ b12)
        | (a13 ^ b13)
        | (a14 ^ b14)
        | (a15 ^ b15)
        | (a16 ^ b16)
        | (a17 ^ b17))
        == 0
}

pub fn chain(at: Position, i: usize, mut value: Hash, start: usize, stop: usize) -> Hash {
    let mut j = start;
    while j < stop {
        value = at.th(CHAIN, i, j, &value);
        j += 1;
    }
    value
}

#[allow(
    clippy::cast_lossless,
    reason = "direct integer widening avoids From trait calls in MIR"
)]
pub const fn unpack_digits(h: &Hash) -> [usize; V] {
    let raw = *h;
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
    ] = raw;
    [
        (b0 >> 4) as usize,
        (b0 & 15) as usize,
        (b1 >> 4) as usize,
        (b1 & 15) as usize,
        (b2 >> 4) as usize,
        (b2 & 15) as usize,
        (b3 >> 4) as usize,
        (b3 & 15) as usize,
        (b4 >> 4) as usize,
        (b4 & 15) as usize,
        (b5 >> 4) as usize,
        (b5 & 15) as usize,
        (b6 >> 4) as usize,
        (b6 & 15) as usize,
        (b7 >> 4) as usize,
        (b7 & 15) as usize,
        (b8 >> 4) as usize,
        (b8 & 15) as usize,
        (b9 >> 4) as usize,
        (b9 & 15) as usize,
        (b10 >> 4) as usize,
        (b10 & 15) as usize,
        (b11 >> 4) as usize,
        (b11 & 15) as usize,
        (b12 >> 4) as usize,
        (b12 & 15) as usize,
        (b13 >> 4) as usize,
        (b13 & 15) as usize,
        (b14 >> 4) as usize,
        (b14 & 15) as usize,
        (b15 >> 4) as usize,
        (b15 & 15) as usize,
        (b16 >> 4) as usize,
        (b16 & 15) as usize,
        (b17 >> 4) as usize,
        (b17 & 15) as usize,
    ]
}

#[allow(
    clippy::cast_lossless,
    reason = "direct integer widening avoids From trait calls in MIR"
)]
pub const fn digits_sum(h: &Hash) -> usize {
    let raw = *h;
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
    ] = raw;
    ((b0 >> 4) as usize + (b0 & 15) as usize)
        + ((b1 >> 4) as usize + (b1 & 15) as usize)
        + ((b2 >> 4) as usize + (b2 & 15) as usize)
        + ((b3 >> 4) as usize + (b3 & 15) as usize)
        + ((b4 >> 4) as usize + (b4 & 15) as usize)
        + ((b5 >> 4) as usize + (b5 & 15) as usize)
        + ((b6 >> 4) as usize + (b6 & 15) as usize)
        + ((b7 >> 4) as usize + (b7 & 15) as usize)
        + ((b8 >> 4) as usize + (b8 & 15) as usize)
        + ((b9 >> 4) as usize + (b9 & 15) as usize)
        + ((b10 >> 4) as usize + (b10 & 15) as usize)
        + ((b11 >> 4) as usize + (b11 & 15) as usize)
        + ((b12 >> 4) as usize + (b12 & 15) as usize)
        + ((b13 >> 4) as usize + (b13 & 15) as usize)
        + ((b14 >> 4) as usize + (b14 & 15) as usize)
        + ((b15 >> 4) as usize + (b15 & 15) as usize)
        + ((b16 >> 4) as usize + (b16 & 15) as usize)
        + ((b17 >> 4) as usize + (b17 & 15) as usize)
}

pub const fn digits_from_hash(h: &Hash) -> Option<[usize; V]> {
    if digits_sum(h) == T {
        Some(unpack_digits(h))
    } else {
        None
    }
}

pub const fn digits(at: Position, m: &Hash, counter: [u8; 4]) -> Option<[usize; V]> {
    let h = keccak256_encoding(at.p, &at.adrs(ENCODING, 0, 0), m, counter);
    digits_from_hash(&h)
}

pub fn wots_pk_from_sig(at: Position, m: &Hash, sig: &[u8], offset: usize) -> Option<Hash> {
    if offset > sig.len() || sig.len() - offset < WOTS_LEN {
        return None;
    }
    let counter = [sig[offset], sig[offset + 1], sig[offset + 2], sig[offset + 3]];
    let x = digits(at, m, counter)?;
    let mut ends = [0_u8; V * N];
    let mut i = 0;
    while i < V {
        let value = read_hash(sig, offset + 4 + i * N);
        let end = chain(at, i, value, x[i], W - 1);
        write_hash(&mut ends, i * N, &end);
        i += 1;
    }
    Some(at.th(WOTS_PK, 0, 0, &ends))
}

pub fn tree_node(p: &Hash, layer: usize, tree: usize, z: usize, i: usize, x: &[u8]) -> Hash {
    th(p, &adrs(layer, tree, TREE, 0, z, i), x)
}

pub fn fors_node(at: Position, c: usize, z: usize, i: usize, x: &[u8]) -> Hash {
    let shift = A.saturating_sub(z);
    at.th(FORS_TREE, z, (c << shift).wrapping_add(i), x)
}

#[allow(
    clippy::too_many_arguments,
    reason = "explicit parameters avoid closures for Anneal MIR"
)]
pub fn climb(
    at: Position,
    is_fors: bool,
    c: usize,
    mut value: Hash,
    index: usize,
    path: &[u8],
    offset: usize,
    height: usize,
) -> Hash {
    if height <= 31 && offset <= path.len() && height * N <= path.len() - offset {
        let mut step = 0;
        while step < height {
            let sibling = read_hash(path, offset + step * N);
            let children = if (index >> step) & 1 == 0 {
                concat_hashes(value, sibling)
            } else {
                concat_hashes(sibling, value)
            };
            let z = step + 1;
            let parent = index >> z;
            value = if is_fors {
                fors_node(at, c, z, parent, &children)
            } else {
                tree_node(at.p, at.layer, at.tree, z, parent, &children)
            };
            step += 1;
        }
    }
    value
}

pub fn fors_pk_from_sig(at: Position, indices: &[usize; K], sig: &[u8], offset: usize) -> Hash {
    let mut roots = [0_u8; K * N];
    if offset <= sig.len() && sig.len() - offset >= FORS_LEN {
        let mut c = 0;
        while c < K {
            let base = offset + c * OPENING_LEN;
            let s = indices[c];
            let secret = read_hash(sig, base);
            let leaf = fors_node(at, c, 0, s, &secret);
            let root = climb(at, true, c, leaf, s, sig, base + N, A);
            write_hash(&mut roots, c * N, &root);
            c += 1;
        }
    }
    at.th(FORS_ROOTS, 0, 0, &roots)
}

// FIPS 205 byte-aligned layout: bytes 0..20 FORS indices (four 10-bit values per 5 bytes),
// bytes 20..23 low 23 bits (tree), byte 23 low 5 bits (leaf).
#[allow(
    clippy::cast_lossless,
    reason = "direct integer widening avoids From trait calls in MIR"
)]
pub const fn digest_fields(d: &[u8; 24]) -> (usize, [usize; K]) {
    let raw = *d;
    let [
        d0,
        d1,
        d2,
        d3,
        d4,
        d5,
        d6,
        d7,
        d8,
        d9,
        d10,
        d11,
        d12,
        d13,
        d14,
        d15,
        d16,
        d17,
        d18,
        d19,
        d20,
        d21,
        d22,
        d23,
    ] = raw;
    let index =
        (((d20 & 0x7f) as usize) << 21) | ((d21 as usize) << 13) | ((d22 as usize) << 5) | ((d23 & 0x1f) as usize);
    let indices = [
        ((d0 as usize) << 2) | ((d1 >> 6) as usize),
        (((d1 & 0x3f) as usize) << 4) | ((d2 >> 4) as usize),
        (((d2 & 0x0f) as usize) << 6) | ((d3 >> 2) as usize),
        (((d3 & 0x03) as usize) << 8) | (d4 as usize),
        ((d5 as usize) << 2) | ((d6 >> 6) as usize),
        (((d6 & 0x3f) as usize) << 4) | ((d7 >> 4) as usize),
        (((d7 & 0x0f) as usize) << 6) | ((d8 >> 2) as usize),
        (((d8 & 0x03) as usize) << 8) | (d9 as usize),
        ((d10 as usize) << 2) | ((d11 >> 6) as usize),
        (((d11 & 0x3f) as usize) << 4) | ((d12 >> 4) as usize),
        (((d12 & 0x0f) as usize) << 6) | ((d13 >> 2) as usize),
        (((d13 & 0x03) as usize) << 8) | (d14 as usize),
        ((d15 as usize) << 2) | ((d16 >> 6) as usize),
        (((d16 & 0x3f) as usize) << 4) | ((d17 >> 4) as usize),
        (((d17 & 0x0f) as usize) << 6) | ((d18 >> 2) as usize),
        (((d18 & 0x03) as usize) << 8) | (d19 as usize),
    ];
    (index, indices)
}

pub const fn digest(r: &Hash, p: &Hash, root: &Hash, m: &[u8; MESSAGE_LEN]) -> (usize, [usize; K]) {
    let d = keccak256_digest(r, p, root, &FRAME, m);
    digest_fields(&d)
}

pub const fn position_coords(index: usize, layer: usize) -> (usize, usize) {
    match layer {
        0 => (index >> 5, index & 0x1f),
        1 => {
            let e = index >> 5;
            (e >> 5, e & 0x1f)
        }
        2 => {
            let e = index >> 10;
            (e >> 18, e & 0x3_ffff)
        }
        _ => (index >> 28, 0),
    }
}

pub const fn position(p: &Hash, index: usize, layer: usize) -> Position<'_> {
    let (tree, leaf) = position_coords(index, layer);
    Position { p, layer, tree, leaf }
}

pub fn verify_layer(
    p: &Hash,
    index: usize,
    layer: usize,
    m: &Hash,
    sig: &[u8],
    offset: usize,
    height: usize,
) -> Option<Hash> {
    let at = position(p, index, layer);
    let pk = wots_pk_from_sig(at, m, sig, offset)?;
    Some(climb(at, false, 0, pk, at.leaf, sig, offset + WOTS_LEN, height))
}

/// A leanSPHINCS public key (`P || root`, 36 bytes).
///
/// ```
/// # use leansphincs::{VerifyingKey, MESSAGE_LEN, PUBLIC_KEY_LEN, SIGNATURE_LEN};
/// let key = VerifyingKey::from_bytes(&[0; PUBLIC_KEY_LEN]);
/// assert!(key.verify(&[0; MESSAGE_LEN], &[0; SIGNATURE_LEN]).is_err());
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VerifyingKey {
    pub(crate) p: Hash,
    pub(crate) root: Hash,
}

impl VerifyingKey {
    /// Decodes a verifying key from its 36-byte representation.
    #[must_use]
    pub const fn from_bytes(bytes: &[u8; PUBLIC_KEY_LEN]) -> Self {
        let raw = *bytes;
        let [
            p0,
            p1,
            p2,
            p3,
            p4,
            p5,
            p6,
            p7,
            p8,
            p9,
            p10,
            p11,
            p12,
            p13,
            p14,
            p15,
            p16,
            p17,
            r0,
            r1,
            r2,
            r3,
            r4,
            r5,
            r6,
            r7,
            r8,
            r9,
            r10,
            r11,
            r12,
            r13,
            r14,
            r15,
            r16,
            r17,
        ] = raw;
        Self {
            p: [
                p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17,
            ],
            root: [
                r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17,
            ],
        }
    }

    /// Encodes this verifying key into its 36-byte representation.
    #[must_use]
    pub const fn to_bytes(&self) -> [u8; PUBLIC_KEY_LEN] {
        let key = *self;
        concat_hashes(key.p, key.root)
    }

    /// Verifies that `signature` is a valid signature of `message` under this key.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidSignature`] if verification fails.
    pub fn verify(&self, message: &[u8; MESSAGE_LEN], signature: &[u8; SIGNATURE_LEN]) -> Result<(), Error> {
        match self.root_from_sig(message, signature) {
            Some(root) if hashes_eq(root, self.root) => Ok(()),
            _ => Err(Error::InvalidSignature),
        }
    }

    fn root_from_sig(&self, message: &[u8; MESSAGE_LEN], signature: &[u8; SIGNATURE_LEN]) -> Option<Hash> {
        let r = read_hash(signature, 0);
        let (index, indices) = digest(&r, &self.p, &self.root, message);
        let m = fors_pk_from_sig(position(&self.p, index, 0), &indices, signature, N);
        let s0 = N + FORS_LEN;
        let m = verify_layer(&self.p, index, 0, &m, signature, s0, LAYERS[0])?;
        let s1 = s0 + WOTS_LEN + LAYERS[0] * N;
        let m = verify_layer(&self.p, index, 1, &m, signature, s1, LAYERS[1])?;
        let s2 = s1 + WOTS_LEN + LAYERS[1] * N;
        verify_layer(&self.p, index, 2, &m, signature, s2, LAYERS[2])
    }
}
