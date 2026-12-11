module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Data.List.TakeDrop
public import Init.Data.UInt.Basic
public import Trusted.MirSemantics

@[expose] public section

/-!
# Reference Specification of leanSPHINCS (`Spec.Model`)

Pure mathematical definitions matching the normative Lean 4 specification in
`ethereum/lean-sphincs` (`formal/Scheme/Spec.lean`, `formal/Scheme/Keccak.lean`,
and `formal/Scheme/Shake.lean`, commit `164608f`), together with the minimal
value-encoding bridge to `Trusted.MirSemantics.Val`.

This module imports no `Anneal.*` proof automation and defines every operation
in the mathematical style of the upstream specification rather than echoing the
Rust implementation.
-/

namespace Spec.Model

open Trusted.MirAst Trusted.MirSemantics

/-! ## Parameters (`Spec.lean`) -/

def N : Nat := 18
def LAYERS : List Nat := [5, 5, 18]
def K : Nat := 16
def A : Nat := 10
def V : Nat := 36
def W : Nat := 16
def T : Nat := 340
def MSG_LEN : Nat := 36
def RATE : Nat := 136
def RATE_LANES : Nat := 17

def listNatSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listNatSum xs

def listGetD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listGetD xs n d

def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSet xs n v

def listMapOpt {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, listMapOpt f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

/-! ## Big-Endian Encodings & Compressed Address (`Spec.lean`) -/

/-- `x` encoded on `width` bytes, big-endian (`Spec.be`). -/
def be (width x : Nat) : List UInt8 :=
  (List.range width).reverse.map fun i => UInt8.ofNat (x / Nat.pow 256 i)

/-- Big-endian natural number value of a byte string (`Spec.toNat`). -/
def toNat (xs : List UInt8) : Nat :=
  xs.foldl (fun n byte => 256 * n + byte.toNat) 0

/-- 22-byte FIPS 205 compressed address `ADRSc` (`Spec.adrs`):
layer (1B) ‖ tree (8B) ‖ type (1B) ‖ keypair (4B) ‖ word2 (4B) ‖ word3 (4B). -/
def specAdrs (layer tree typ keypair word2 word3 : Nat) : List UInt8 :=
  be 1 layer ++ be 8 tree ++ be 1 typ ++ be 4 keypair ++ be 4 word2 ++ be 4 word3

/-! ## Hypertree Position (`Spec.lean`) -/

/-- `(tree, leaf)` of hypertree index `index` at `layer` (`Spec.position`). -/
def specPosition (index layer : Nat) : Nat × Nat :=
  let e := index / Nat.pow 2 (listNatSum (LAYERS.take layer))
  let h := listGetD LAYERS layer 0
  (e / Nat.pow 2 h, e % Nat.pow 2 h)

/-! ## Public Key Serialization & Hash Helpers (`Spec.lean`) -/

/-- Split a 36-byte public key into `(P, root)` (`Spec.verify`). -/
def specFromBytes (pk : List UInt8) : List UInt8 × List UInt8 :=
  (pk.take N, pk.drop N)

/-- Concatenate `(P, root)` into a 36-byte public key. -/
def specToBytes (p root : List UInt8) : List UInt8 :=
  p ++ root

/-- Byte-for-byte equality of two byte lists. -/
def bytesEq (a b : List UInt8) : Bool :=
  a == b

/-- Extract `N` bytes starting at `offset`, or `N` zero bytes if out of bounds. -/
def specReadHash (bytes : List UInt8) (offset : Nat) : List UInt8 :=
  if offset ≤ bytes.length && N ≤ bytes.length - offset then
    (List.range N).map fun k => listGetD bytes (offset + k) 0
  else
    List.replicate N 0

/-- Overwrite `N` bytes in `dst` starting at `offset` if in bounds. -/
def specWriteHash (dst : List UInt8) (offset : Nat) (h : List UInt8) : List UInt8 :=
  if offset ≤ dst.length && N ≤ dst.length - offset then
    (List.range dst.length).map fun idx =>
      if offset ≤ idx && idx < offset + N then
        listGetD h (idx - offset) 0
      else
        listGetD dst idx 0
  else
    dst

/-! ## WOTS+C Digit Extraction & Target Sum (`Spec.lean`) -/

/-- The `V = 36` WOTS+C digits (4 bits each, most significant first) from an
`N = 18`-byte hash prefix, matching `Spec.digits` (`h / 2^(256 - 4*(i+1)) % 16`
on the full 32-byte Keccak-256 digest). -/
def specDigits (h : List UInt8) : List Nat :=
  let n := toNat h
  (List.range V).map fun i => (n / Nat.pow 2 (144 - 4 * (i + 1))) % 16

/-- Sum of the `V = 36` WOTS+C digits. -/
def specDigitsSum (h : List UInt8) : Nat :=
  listNatSum (specDigits h)

/-- Accept the digits iff their sum equals `T = 340` (`Spec.wotsPkFromSig`). -/
def specDigitsFromHash (h : List UInt8) : Option (List Nat) :=
  if specDigitsSum h == T then some (specDigits h) else none

/-! ## `H_msg` Digest Bit Layout (`Spec.lean`) -/

/-- The 28-bit hypertree leaf index from the 24-byte `H_msg` digest (`Spec.digest`). -/
def specDigestIndex (d : List UInt8) : Nat :=
  (toNat ((d.drop 20).take 3) % Nat.pow 2 23) * Nat.pow 2 5 +
    (listGetD d 23 0).toNat % Nat.pow 2 5

/-- The `K = 16` 10-bit FORS tree indices from the 24-byte `H_msg` digest (`Spec.digest`). -/
def specDigestForsIndices (d : List UInt8) : List Nat :=
  let bits := toNat (d.take 20)
  (List.range K).map fun c => (bits / Nat.pow 2 (160 - A * (c + 1))) % Nat.pow 2 A

/-! ## Keccak-f[1600] & Sponge Primitives (`Keccak.lean`, `Shake.lean`) -/

/-- The 24 round constants of Keccak-f[1600] (`Keccak.keccakRC`). -/
def specKeccakRC : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008
]

/-- Per-lane rotation offset `ρ` indexed by `x + 5y` (`Keccak.keccakRho`). -/
def specKeccakRho : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- Lane permutation `π`: where lane `i = x + 5y` lands (`Keccak.keccakPi`). -/
def specKeccakPi (i : Nat) : Nat :=
  i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

/-- Rotate a 64-bit lane left by `n < 64` bits (`Keccak.rot`). -/
def specRot64 (x : UInt64) (n : Nat) : UInt64 :=
  if n == 0 then x else (x <<< UInt64.ofNat n) ||| (x >>> UInt64.ofNat (64 - n))

/-- θ step of Keccak-f[1600] (`Keccak.linear`, part 1). -/
def specKeccakTheta (a : List UInt64) : List UInt64 :=
  let lane : Nat → UInt64 := fun i => listGetD a i 0
  let c : List UInt64 := (List.range 5).map fun x =>
    lane x ^^^ lane (x + 5) ^^^ lane (x + 10) ^^^ lane (x + 15) ^^^ lane (x + 20)
  (List.range 25).map fun i =>
    lane i ^^^ listGetD c ((i + 4) % 5) 0 ^^^ specRot64 (listGetD c ((i + 1) % 5) 0) 1

/-- ρ and π steps of Keccak-f[1600] (`Keccak.linear`, part 2). -/
def specKeccakRhoPi (a : List UInt64) : List UInt64 :=
  (List.range 25).foldl
    (fun b i => listSet b (specKeccakPi i) (specRot64 (listGetD a i 0) (listGetD specKeccakRho i 0)))
    (List.replicate 25 0)

/-- χ and ι steps of Keccak-f[1600] (`Keccak.round`, part 2). -/
def specKeccakChiIota (b : List UInt64) (rc : UInt64) : List UInt64 :=
  let lane : Nat → UInt64 := fun i => listGetD b i 0
  let chi : List UInt64 := (List.range 25).map fun i =>
    lane i ^^^ (~~~ lane (i - i % 5 + (i + 1) % 5) &&& lane (i - i % 5 + (i + 2) % 5))
  listSet chi 0 (listGetD chi 0 0 ^^^ rc)

/-- One round of Keccak-f[1600] (`Keccak.round`). -/
def specKeccakRound (a : List UInt64) (rc : UInt64) : List UInt64 :=
  specKeccakChiIota (specKeccakRhoPi (specKeccakTheta a)) rc

/-- All 24 rounds of Keccak-f[1600] (`Keccak.keccakF1600`). -/
def specKeccakF1600 (a : List UInt64) : List UInt64 :=
  specKeccakRC.foldl specKeccakRound a

/-- Little-endian 64-bit lane from 8 bytes at `8 * i` (`Keccak.littleEndianLane`). -/
def specLittleEndianLane (bytes : List UInt8) (i : Nat) : UInt64 :=
  (List.range 8).foldl
    (fun acc k => acc ||| ((listGetD bytes (8 * i + k) 0).toUInt64 <<< UInt64.ofNat (8 * k)))
    0

/-- XOR up to `RATE_LANES = 17` little-endian lanes from `block` into `state` (`Keccak.absorbBlockWith`). -/
def specXorBlock (state : List UInt64) (block : List UInt8) : List UInt64 :=
  (List.range state.length).map fun i =>
    if i < RATE_LANES && 8 * i + 7 < block.length then
      listGetD state i 0 ^^^ specLittleEndianLane block i
    else
      listGetD state i 0

/-- Extract byte `k` (little-endian) of a 64-bit lane (`Keccak.wordBytes`). -/
def specWordByte (w : UInt64) (k : Nat) : UInt8 :=
  UInt8.ofNat ((w >>> UInt64.ofNat (8 * k)).toNat)

/-- Squeeze up to `RATE = 136` rate bytes of `state` into `out` starting at `offset` (`Shake.rateBytes`). -/
def specSqueezeBlockAt (state : List UInt64) (out : List UInt8) (offset : Nat) : List UInt8 :=
  if offset < out.length then
    (List.range out.length).map fun idx =>
      if offset ≤ idx && idx - offset < RATE && (idx - offset) / 8 < state.length then
        let j := idx - offset
        specWordByte (listGetD state (j / 8) 0) (j % 8)
      else
        listGetD out idx 0
  else
    out

/-- Copy `min(src.length, dst.length - offset)` bytes from `src` into `dst` at `offset`. -/
def specCopyInto (dst : List UInt8) (offset : Nat) (src : List UInt8) : List UInt8 :=
  if offset ≤ dst.length then
    (List.range dst.length).map fun idx =>
      if offset ≤ idx && idx - offset < src.length then
        listGetD src (idx - offset) 0
      else
        listGetD dst idx 0
  else
    dst

/-! ## MIR Profile v2 Value & Contract Helpers -/

def byteVal (b : UInt8) : Val :=
  .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩

def u64Val (w : UInt64) : Val :=
  .scalar ⟨.i64, false, BitVec.ofNat 128 w.toNat⟩

def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

def bytesVal (bs : List UInt8) : Val :=
  .array (bs.map byteVal)

def usizesVal (ns : List Nat) : Val :=
  .array (ns.map usizeVal)

def stateVal (ws : List UInt64) : Val :=
  .array (ws.map u64Val)

def extractU8? : Val → Option UInt8
  | .scalar ⟨.i8, false, bits⟩ => some (UInt8.ofNat bits.toNat)
  | _ => none

def extractU64? : Val → Option UInt64
  | .scalar ⟨.i64, false, bits⟩ => some (UInt64.ofNat bits.toNat)
  | _ => none

def extractBytes? : Val → Option (List UInt8)
  | .array vs => listMapOpt extractU8? vs
  | _ => none

def extractState? : Val → Option (List UInt64)
  | .array vs => listMapOpt extractU64? vs
  | _ => none

/-- Read a sized value at pointer `p` in `cm`. -/
noncomputable def loadPtr (cm : CallerMemory) (ty : MirTy) (p : PtrVal) : Option Val :=
  match p.allocId with
  | none => none
  | some aid =>
    match loadIndirectV2 (entryMemoryWithCaller cm) ty ⟨aid, p.offsetBytes.toNat⟩ with
    | .ok (some v) => some v
    | _ => none

/-- Read a `[u8; len]` array through a reference/pointer in `cm`. -/
noncomputable def readByteArray (cm : CallerMemory) (len : Nat) (p : PtrVal) : Option (List UInt8) :=
  match loadPtr cm (.array (.int .i8 false) len) p with
  | some v => extractBytes? v
  | none => none

/-- Read a `[u64; 25]` Keccak state through a reference/pointer in `cm`. -/
noncomputable def readState (cm : CallerMemory) (p : PtrVal) : Option (List UInt64) :=
  match loadPtr cm (.array (.int .i64 false) 25) p with
  | some v => extractState? v
  | none => none

/-- Read `len` bytes from a `&[u8]` / `&mut [u8]` slice in `cm`. -/
noncomputable def readByteSlice (cm : CallerMemory) (p : PtrVal) (len : Nat) : Option (List UInt8) :=
  match p.allocId with
  | none => if len == 0 then some [] else none
  | some aid =>
    listMapOpt (fun i =>
      match loadIndirectV2 (entryMemoryWithCaller cm) (.int .i8 false) ⟨aid, p.offsetBytes.toNat + i⟩ with
      | .ok (some v) => extractU8? v
      | _ => none) (List.range len)

/-- Read `len` `u64` lanes from a `&[u64]` / `&mut [u64]` slice in `cm`. -/
noncomputable def readU64Slice (cm : CallerMemory) (p : PtrVal) (len : Nat) : Option (List UInt64) :=
  match p.allocId with
  | none => if len == 0 then some [] else none
  | some aid =>
    listMapOpt (fun i =>
      match loadIndirectV2 (entryMemoryWithCaller cm) (.int .i64 false) ⟨aid, p.offsetBytes.toNat + 8 * i⟩ with
      | .ok (some v) => extractU64? v
      | _ => none) (List.range len)

/-- Lookup a captured body by its Rust compiler identity string. -/
def hasBody (p : Program) (ident : String) (P : DefId → Body → Prop) : Prop :=
  ∃ defId body, Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = ident ∧ P defId body

/-- Total correctness at entry `q`: terminates without divergence, panic, abort,
or unwind, returning exactly `out`. -/
noncomputable def returnsExact (p : Program) (defId : DefId) (q : Query) (out : Out) : Prop :=
  ¬ DivergesV2 (entryProgForBody p defId) q ∧
  BehaviorV2 (entryProgForBody p defId) q (.returned out) ∧
  SatisfiesPostV2 (entryProgForBody p defId) q (fun t => t = .returned out)

/-- Memory outside `[lo, hi)` of allocation `aid` is unchanged between `cm0` and `cm1`. -/
def untouchedOutside (cm0 cm1 : CallerMemory) (aid : Nat) (lo hi : Nat) : Prop :=
  ∀ a0, findAllocation aid cm0.allocations = some a0 →
    (∀ id, id ≠ aid → findAllocation id cm1.allocations = findAllocation id cm0.allocations) ∧
    ∃ a1, findAllocation aid cm1.allocations = some a1 ∧
      a1.live = a0.live ∧
      a1.bytes.length = a0.bytes.length ∧
      (∀ idx, idx < a0.bytes.length → (idx < lo ∨ hi ≤ idx) →
        Trusted.MirSemantics.getElem? a1.bytes idx = Trusted.MirSemantics.getElem? a0.bytes idx)

end Spec.Model

end
