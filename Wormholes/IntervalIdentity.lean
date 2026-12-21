module

public import Wormholes.IntervalCylinderStep
public import Wormholes.IntervalRelay

/-!
# Attaching an identity cylinder preserves arbitrary interval and circle data
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
namespace Cylinder

variable [Finite β] (f : IntervalBordism α β)

theorem track (S : Finset β) :
    (stage f S).Tracks f.gluingData (pos α S) ∧ (stage f S).closed = f.gluingData.closed := by
  induction S using Finset.induction_on with
  | empty =>
    rw [stage_empty, pos_empty]
    exact ⟨⟨Sum.inl_injective,fun _ => rfl,fun _ => rfl⟩,mul_one _⟩
  | @insert b S hb ih =>
    obtain ⟨hm,hw⟩ := untouched f hb
    have he : middle α β b =
        ⟨pos α S (.inr b),Sum.inr (.inl b),1⟩ := by simp [pos,hb,middle]
    rw [step f S hb, pos_update, he]
    exact ⟨ih.1.relay (.inr b) _ _ (fresh_input α S b) (fresh_output α hb)
      hm hw (stage_valid f S) f.valid f.full (by simp),
      (ih.1.relay_closed (.inr b) _ (fresh_input α S b)).trans ih.2⟩

end Cylinder

@[simp] theorem ident_comp [Finite β] (f : IntervalBordism α β) : comp (ident β) f = f := by
  have h := Cylinder.track f (points β)
  rw [Cylinder.stage_final, Cylinder.pos_all] at h
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · funext x
    apply (outer α β β).injective
    exact (IntervalGluingData.pad_mate _ _ _).symm.trans (h.1.mate x)
  · funext x
    exact (IntervalGluingData.pad_weight _ _ _).symm.trans (h.1.preservesWeight x)
  · exact h.2

end IntervalDiagram

end Wormholes.PinPair
