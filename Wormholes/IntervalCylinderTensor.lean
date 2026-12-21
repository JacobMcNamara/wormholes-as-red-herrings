module

public import Wormholes.IntervalIdentity
public import Wormholes.IntervalTensor
public import Wormholes.IntervalTrace

/-!
# A cylinder on a disjoint union and its naturality under changes of boundary identification
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
@[simp] theorem pair_ident (α β : Type*) :
    pair (ident α) (ident β) = ident (α ⊕ β) := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · funext x
    rcases x with (a|b)|(a|b) <;> rfl
  · funext x
    rcases x with (a|b)|(a|b) <;> simp [IntervalGluingData.transport, IntervalGluingData.sum, Signed.withPositiveSigns, Equiv.sumSumSumComm, ident]
  · exact one_mul _

@[simp] theorem ident_transport (u : Signed α β) :
    (ident α).transport (Signed.pair u u) = ident β := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · funext y
    obtain ⟨x,rfl⟩ := (Signed.pair u u).pointEquiv.surjective y
    rw [transport_gluingData,IntervalGluingData.transport_mate]
    cases x <;> rfl
  · funext y
    obtain ⟨x,rfl⟩ := (Signed.pair u u).pointEquiv.surjective y
    rw [transport_gluingData,IntervalGluingData.transport_weight]
    cases x <;> simp [Signed.pair, ident, Int.units_mul_self]
  · rfl

/-- The closed diagrams are exactly the circle multisets. -/
def closed : IntervalBordism Empty Empty ≃ Circles where
  toFun f := f.gluingData.closed
  invFun c := {
    gluingData := ⟨id,fun _ => 1,c⟩
    valid := ⟨fun _ => rfl,fun _ _ => rfl,fun x => isEmptyElim x⟩
    full := fun x => isEmptyElim x }
  left_inv := by
    intro f
    apply IntervalDiagram.ext
    exact IntervalGluingData.ext (funext fun x => isEmptyElim x) (funext fun x => isEmptyElim x) rfl
  right_inv _ := rfl

@[simp] theorem closed_one : closed.symm 1 = ident Empty :=
  closed.injective (closed.apply_symm_apply 1)

@[simp] theorem points_empty : points Empty = ∅ := by
  ext x; exact isEmptyElim x

theorem closed_comp (g f : IntervalBordism Empty Empty) : closed (comp g f) = closed g * closed f := by
  change (comp g f).gluingData.closed = g.gluingData.closed * f.gluingData.closed
  rw [← IntervalGluingData.pad_closed _ (outer Empty Empty Empty), comp_pad]
  simp [joins, mul_comm]

@[simp] theorem trace_empty (c : ℤˣ) (f : IntervalBordism Empty Empty) : trace c f = closed f := by
  simp only [trace, loops, points_empty, Finset.image_empty, IntervalGluingData.glue_empty]
  rfl

end IntervalDiagram

end Wormholes.PinPair
