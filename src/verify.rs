#![allow(clippy::chunks_exact_to_as_chunks, reason = "Aeneas lacks as_chunks")]

use crate::Error;
use crate::hash::{CHAIN, ENCODING, FORS_ROOTS, FORS_TREE, Hash, Position, TREE, WOTS_PK, adrs, th};
use crate::keccak::keccak256;
use crate::params::{
    A, FORS_LEN, FRAME, K, LAYERS, MESSAGE_LEN, N, OPENING_LEN, PUBLIC_KEY_LEN, SIGNATURE_LEN, T, V, W, WOTS_LEN,
};

// Aeneas does not model `?` on Option yet. Expand it to an ordinary match.
macro_rules! try_some {
    ($expr:expr) => {
        match $expr {
            Some(value) => value,
            None => return None,
        }
    };
}

// Aeneas lacks `split_first_chunk` and `as_chunks`. Callers use `split_at` or
// `chunks_exact` to supply exactly L bytes, which we copy into an array here.
fn read<const L: usize>(bytes: &[u8]) -> [u8; L] {
    let mut out = [0; L];
    out.copy_from_slice(bytes);
    out
}

pub fn chain(at: Position, i: usize, mut value: Hash, mut start: usize, stop: usize) -> Hash {
    // Aeneas cannot translate `(start..stop).fold(...)` yet.
    while start < stop {
        value = at.th(CHAIN, i, start, &value);
        start += 1;
    }
    value
}

// Aeneas models iteration over a borrowed slice but lacks `Iterator::sum`.
fn sum(values: &[usize]) -> usize {
    let mut total = 0;
    for &value in values {
        total += value;
    }
    total
}

pub fn digits_from_hash(h: &Hash) -> Option<[usize; V]> {
    let x: [usize; V] = core::array::from_fn(|i| usize::from((h[i / 2] >> (4 - 4 * (i % 2))) & 15));
    if sum(&x) == T { Some(x) } else { None }
}

pub fn digits(at: Position, m: &Hash, counter: [u8; 4]) -> Option<[usize; V]> {
    let h: Hash = keccak256(&[at.p, &at.adrs(ENCODING, 0, 0), m, &counter]);
    digits_from_hash(&h)
}

pub fn wots_pk_from_sig(at: Position, m: &Hash, sig: &[u8]) -> Option<Hash> {
    let (counter, values) = sig.split_at(4);
    let x = try_some!(digits(at, m, read(counter)));
    // Keep WOTS ends, Merkle children and FORS roots flat because Aeneas lacks `as_flattened`.
    let mut ends = [0; V * N];
    for (i, value) in values.chunks_exact(N).enumerate() {
        let end = chain(at, i, read(value), x[i], W - 1);
        ends[i * N..i * N + N].copy_from_slice(&end);
    }
    Some(at.th(WOTS_PK, 0, 0, &ends))
}

pub fn tree_node(p: &Hash, layer: usize, tree: usize) -> impl Fn(usize, usize, &[u8]) -> Hash {
    move |z, i, x| th(p, &adrs(layer, tree, TREE, 0, z, i), x)
}

pub fn climb(node: impl Fn(usize, usize, &[u8]) -> Hash, mut value: Hash, index: usize, path: &[u8]) -> Hash {
    for (level, sibling) in path.chunks_exact(N).enumerate() {
        let sibling: Hash = read(sibling);
        let (left, right) = if (index >> level) & 1 == 0 {
            (value, sibling)
        } else {
            (sibling, value)
        };
        let mut children = [0; 2 * N];
        children[..N].copy_from_slice(&left);
        children[N..].copy_from_slice(&right);
        let z = level + 1;
        value = node(z, index >> z, &children);
    }
    value
}

pub fn fors_node(at: Position, c: usize) -> impl Fn(usize, usize, &[u8]) -> Hash {
    move |z, i, x| at.th(FORS_TREE, z, (c << (A - z)) + i, x)
}

pub fn fors_pk_from_sig(at: Position, indices: &[usize; K], sig: &[u8]) -> Hash {
    let mut roots = [0; K * N];
    for (c, opening) in sig.chunks_exact(OPENING_LEN).enumerate() {
        let node = fors_node(at, c);
        let s = indices[c];
        let (secret, path) = opening.split_at(N);
        let leaf = node(0, s, secret);
        let root = climb(node, leaf, s, path);
        roots[c * N..c * N + N].copy_from_slice(&root);
    }
    at.th(FORS_ROOTS, 0, 0, &roots)
}

// Read bits MSB first with the same explicit loop as `chain` because Aeneas
// cannot translate a range followed by `fold`.
fn bits(d: &[u8; 27], from: usize, count: usize) -> usize {
    let mut n = 0;
    let mut i = from;
    while i < from + count {
        n = (n << 1) | usize::from((d[i / 8] >> (7 - i % 8)) & 1);
        i += 1;
    }
    n
}

// FIPS 205 byte-aligned layout: bytes 0..22 FORS indices, 22..26 low 25 bits (tree), 26 low 5 bits (leaf).
pub fn digest(r: &Hash, p: &Hash, root: &Hash, m: &[u8; MESSAGE_LEN]) -> (usize, [usize; K]) {
    let d: [u8; 27] = keccak256(&[r, p, root, FRAME, m]);
    (
        (bits(&d, 183, 25) << 5) | bits(&d, 211, 5),
        core::array::from_fn(|c| bits(&d, A * c, A)),
    )
}

pub fn position(p: &Hash, index: usize, layer: usize) -> Position<'_> {
    let e = index >> sum(&LAYERS[..layer]);
    Position {
        p,
        layer,
        tree: e >> LAYERS[layer],
        leaf: e % (1 << LAYERS[layer]),
    }
}

/// A leanSPHINCS public key (`P || root`, 40 bytes).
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
    /// Decodes a verifying key from its 40-byte representation.
    #[must_use]
    pub fn from_bytes(bytes: &[u8; PUBLIC_KEY_LEN]) -> Self {
        let (p, root) = bytes.split_at(N);
        Self {
            p: core::array::from_fn(|i| p[i]),
            root: core::array::from_fn(|i| root[i]),
        }
    }

    /// Encodes this verifying key into its 40-byte representation.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; PUBLIC_KEY_LEN] {
        core::array::from_fn(|i| if i < N { self.p[i] } else { self.root[i - N] })
    }

    /// Verifies that `signature` is a valid signature of `message` under this key.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidSignature`] if verification fails.
    pub fn verify(&self, message: &[u8; MESSAGE_LEN], signature: &[u8; SIGNATURE_LEN]) -> Result<(), Error> {
        match self.root_from_sig(message, signature) {
            Some(root) if root == self.root => Ok(()),
            _ => Err(Error::InvalidSignature),
        }
    }

    fn root_from_sig(&self, message: &[u8; MESSAGE_LEN], signature: &[u8; SIGNATURE_LEN]) -> Option<Hash> {
        // Aeneas lacks `split_first_chunk` and `split_at_checked`. The Lean proof
        // checks that each split stays within the fixed-size signature.
        let (r, rest) = signature.split_at(N);
        let (fors, mut rest) = rest.split_at(FORS_LEN);
        let (index, indices) = digest(&read(r), &self.p, &self.root, message);
        let mut m = fors_pk_from_sig(position(&self.p, index, 0), &indices, fors);
        for (layer, &height) in LAYERS.iter().enumerate() {
            let at = position(&self.p, index, layer);
            let (wots, path) = rest.split_at(WOTS_LEN);
            let (path, next) = path.split_at(height * N);
            let node = tree_node(at.p, at.layer, at.tree);
            m = climb(node, try_some!(wots_pk_from_sig(at, &m, wots)), at.leaf, path);
            rest = next;
        }
        Some(m)
    }
}
