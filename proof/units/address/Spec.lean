module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.Data.Nat.Basic
public import Trusted.MirSemantics
public import Spec.Model

@[expose] public section

/-!
# Specification: Addresses and Hypertree Positions (`units/address`)

Formal contracts for:
- `hash::adrs`: 22-byte FIPS 205 compressed address encoding (`Spec.adrs`).
- `hash::Position::adrs`: `Position` method forwarding `(layer, tree, typ, leaf, word2, word3)`.
- `verify::position_coords`: `(tree, leaf)` decomposition for every `(index, layer)` (`Spec.position`).
- `verify::position`: `Position` constructor using `position_coords`.
-/

namespace Spec

open Trusted.MirAst Trusted.MirSemantics Spec.Model

/-- `hash::adrs` terminates without panic/UB, leaves caller memory untouched, and
returns the exact 22-byte `Spec.adrs` encoding for all `usize`/`u8` arguments. -/
noncomputable def adrsContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::hash::adrs" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (layer tree typ keypair word2 word3 : ScalarVal),
        q.args = [.scalar layer, .scalar tree, .scalar typ,
                  .scalar keypair, .scalar word2, .scalar word3] ∧
        returnsExact p defId q
          ⟨bytesVal (specAdrs layer.bits.toNat tree.bits.toNat typ.bits.toNat
              keypair.bits.toNat word2.bits.toNat word3.bits.toNat),
           q.callerMem⟩

/-- `hash::Position::adrs` terminates without panic/UB, leaves caller memory untouched,
and encodes `(self.layer, self.tree, typ, self.leaf, word2, word3)` via `Spec.adrs`. -/
noncomputable def positionAdrsContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::hash::Position::<'_>::adrs" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (pRef : PtrVal) (layer tree leaf typ word2 word3 : ScalarVal),
        q.args = [.tuple [.ptr pRef, .scalar layer, .scalar tree, .scalar leaf],
                  .scalar typ, .scalar word2, .scalar word3] ∧
        returnsExact p defId q
          ⟨bytesVal (specAdrs layer.bits.toNat tree.bits.toNat typ.bits.toNat
              leaf.bits.toNat word2.bits.toNat word3.bits.toNat),
           q.callerMem⟩

/-- `verify::position_coords` terminates without panic/UB, leaves caller memory untouched,
and returns `(tree, leaf) = Spec.position index layer` for every `index, layer : usize`. -/
noncomputable def positionCoordsContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::verify::position_coords" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (index layer : ScalarVal),
        q.args = [.scalar index, .scalar layer] ∧
        let pos := specPosition index.bits.toNat layer.bits.toNat
        returnsExact p defId q
          ⟨.tuple [usizeVal pos.1, usizeVal pos.2], q.callerMem⟩

/-- `verify::position` terminates without panic/UB, leaves caller memory untouched,
and constructs `Position { p, layer, tree, leaf }` with `(tree, leaf) = Spec.position index layer`. -/
noncomputable def positionContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::verify::position" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (pRef : PtrVal) (index layer : ScalarVal),
        q.args = [.ptr pRef, .scalar index, .scalar layer] ∧
        let pos := specPosition index.bits.toNat layer.bits.toNat
        returnsExact p defId q
          ⟨.tuple [.ptr pRef, .scalar layer, usizeVal pos.1, usizeVal pos.2],
           q.callerMem⟩

def specs : SpecsV2 :=
  { safety := fun _ _ => True
    property := fun p =>
      adrsContract p ∧
      positionAdrsContract p ∧
      positionCoordsContract p ∧
      positionContract p }

end Spec

end
