module

public import Wormholes.SmoothTravel
public import Wormholes.SmoothFrameTransport
public import Wormholes.StabilizedMatching

/-!
# Endpoint transports in the two-axis covering
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable

variable {E : Type*} [TopologicalSpace E] [MulAction FrameLifts E] {π : E → M}
    (hp : IsQuotientCoveringMap π FrameLifts) {B : Set M}

namespace Classified
variable (h : Classified B) (l : ∀ x : B, π ⁻¹' {x.val})

def qAt (x : B) := frameTransport hp (h.travel x) (l x) (l (h.mate x))

theorem qAt_eq (x : B) (γ : Path x.val (h.mate x).val) :
    h.qAt hp l x = frameTransport hp γ (l x) (l (h.mate x)) :=
  (frameTransport_homotopic hp (h.travel_unique x γ) _ _).symm

theorem qAt_reverse (x : B) :
    h.qAt hp l (h.mate x) = (h.qAt hp l x)⁻¹ := by
  let γ := (h.travel x).symm.cast rfl (congrArg Subtype.val (h.mate_mate x))
  rw [h.qAt_eq hp l (h.mate x) γ]
  have hrev (y z : B) (δ : Path y.val x.val) (e : z = x) :
      frameTransport hp (δ.cast rfl (congrArg Subtype.val e)) (l y) (l z) =
        frameTransport hp δ (l y) (l x) := by
    subst z
    rfl
  rw [hrev _ _ _ (h.mate_mate x),frameTransport_symm]
  rfl

theorem qAt_relabel (r : B → FrameLifts) (x : B) :
    h.qAt hp (fun y => frameRelabel hp (r y) (l y)) x =
      r (h.mate x) * h.qAt hp l x * (r x)⁻¹ :=
  frameTransport_relabel hp _ _ _ _ _

/-- Choose an orientation separately on each interval component. -/
def side (x : B) : Bool :=
  let : LinearOrder B := linearOrderOfSTO WellOrderingRel
  decide (x < h.mate x)

theorem side_mate (x : B) : h.side (h.mate x) = !(h.side x) := by
  let : LinearOrder B := linearOrderOfSTO WellOrderingRel
  unfold side
  dsimp only
  rw [h.mate_mate]
  rcases lt_or_gt_of_ne (h.mate_ne x) with h|h <;> simp [h,h.not_gt]

end Classified

namespace FrameAxes
variable (frameAxes : FrameAxes E)

include hp in
/-- Every pair of directions occurs over every base point. -/
theorem realizes (x : M) (d : Bool × Bool) :
    ∃ z : π ⁻¹' {x}, frameAxes.axis z.val = d := by
  obtain ⟨z,hz⟩ := hp.surjective x
  obtain ⟨q,hq⟩ := project_surjective (d.1 ^^ (frameAxes.axis z).1,d.2 ^^ (frameAxes.axis z).2)
  refine ⟨frameRelabel hp q ⟨z,hz⟩,?_⟩
  rw [frameRelabel_val,frameAxes.equiv,hq]
  simp

end FrameAxes

end Wormholes.SmoothOne
