module

public import Wormholes.IntervalCylinder

/-!
# A unit interval remains available until its own seam is used
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
namespace Cylinder

variable (f : IntervalBordism α β)

@[simp] theorem stage_empty :
    stage f ∅ = f.gluingData.sum (ident β).gluingData := by simp [stage]

variable [Finite β]

theorem stage_valid (S : Finset β) : (stage f S).Valid :=
  (ready f S).result_valid

theorem untouched {S : Finset β} {b : β} (hb : b ∉ S) :
    (stage f S).mate (.inr (.inl b)) = .inr (.inr b) ∧
    (stage f S).weight (.inr (.inl b)) = 1 := by
  induction S using Finset.induction_on with
  | empty => rw [stage_empty]; exact ⟨rfl,rfl⟩
  | @insert c S hc ih =>
    rw [Finset.mem_insert, not_or] at hb
    obtain ⟨hm,hw⟩ := ih hb.2
    rw [step f S hc]
    simp [IntervalGluingData.sew, middle, SignedEndpointPair.Away, hm, hw, hb.1]

theorem stage_final :
    stage f (points β) = (comp (ident β) f).gluingData.pad (outer α β β) :=
  (comp_pad (ident β) f).symm

end Cylinder

end IntervalDiagram

end Wormholes.PinPair
