module

public import Wormholes.SmoothSpaceSum
public import Wormholes.SmoothPreparation

/-!
# A sewn pair of marked preparations computes the interval reflection form
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable SignModel IntervalDiagram
universe u v w

/-- Value on a closed space. The boundary argument is the empty subset. -/
def closedValue {E : Type*} [TopologicalSpace E] [Finite (ConnectedComponents M)]
    (π : E → M) : ℂ := value (∅ : Set M) π

theorem Space.amplitude_closed {α : Type*} (Z : Space α) (hz : IsEmpty Z.boundary) :
    Z.amplitude = closedValue Z.π := by
  have hb : Z.boundary = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => hz.false ⟨x,hx⟩)
  exact value_map (π := Z.π) (ρ := Z.π) (Homeomorph.refl Z.base) (Homeomorph.refl Z.total)
    (B := ∅) (C := Z.boundary) (by simp [hb]) (fun _ => rfl)

namespace Preparation
variable {α : Type w} [Finite α]

abbrev DoubleNames (α : Type w) := (Empty ⊕ α) ⊕ (α ⊕ Empty)

/-- Glue the outgoing boundary of the second preparation to the
incoming boundary of the reflected first one. -/
def Overlap (P R : Preparation.{u,v,w} α) (Z : Space.{u,v,w} (DoubleNames α)) : Prop :=
  (R.space.sum P.adjoint).Sewn (joins Empty α Empty) Z

namespace Overlap
variable {P R : Preparation.{u,v,w} α} {Z : Space.{u,v,w} (DoubleNames α)}
    (h : Overlap P R Z)

include h

theorem closed : IsEmpty Z.boundary := Space.Sewn.exhaust h exhaust

theorem value_gram : closedValue Z.π = (gram P.diagram R.diagram : ℂ) := by
  rw [← Z.amplitude_closed h.closed,Space.Sewn.value_eq h,Space.sum_gluingData,P.adjoint_gluingData,
    Circles.ζ_apply,gram_glue]
  rfl

theorem phase_mul : closedValue Z.π = (P.phase : ℂ) * (R.phase : ℂ) := by
  rw [h.value_gram,P.pairing R,Int.cast_mul]

theorem well_defined {Z' : Space.{u,v,w} (DoubleNames α)} (h' : Overlap P R Z') :
    closedValue Z.π = closedValue Z'.π := h.value_gram.trans h'.value_gram.symm

end Overlap

theorem self_value {P : Preparation.{u,v,w} α} {Z : Space.{u,v,w} (DoubleNames α)}
    (h : Overlap P P Z) : closedValue Z.π = 1 := by rw [h.value_gram,gram_self,Int.cast_one]

end Preparation

end Wormholes.SmoothOne
