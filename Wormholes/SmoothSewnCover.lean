module

public import Wormholes.SmoothSewnCoverUnique
public import Wormholes.SmoothFiniteCover

/-!
# A principal quaternion covering of the glued base

Compactness and separation of the covering spaces follow from the
corresponding base hypotheses because the frame group is finite.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Glue

open Topology PinPoint.Stable

variable {M N E : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace E] [MulAction FrameLifts E] {π : E → M}
    {B : Set M} {C : Set N} {a b : B}
    (gluing : Glue B C a b) (hp : IsQuotientCoveringMap π FrameLifts)
    (s : π ⁻¹' {a.val}) (t : π ⁻¹' {b.val})

theorem sewnCompact_of_base [CompactSpace M] : CompactSpace (gluing.Sewn hp s t) := by
  let : CompactSpace E := quotientCover_compact hp
  exact gluing.sewnCompact hp s t

instance sewnHausdorff [CompactSpace M] [T2Space M] : T2Space (gluing.Sewn hp s t) := by
  let : CompactSpace E := quotientCover_compact hp
  let : T2Space E := quotientCover_t2 hp
  exact t2Space_quotient_of_closed (gluing.sewSetoid hp s t) (gluing.sewSetoid_closed hp s t)

/-- The glued projection has free quaternion action and is a genuine quotient covering. -/
theorem sewCover [CompactSpace M] [T2Space M] [T2Space N] :
    IsQuotientCoveringMap (gluing.sewProj hp s t) FrameLifts :=
  finite_quotient_cover (gluing.sewProj_quotient hp s t) (gluing.sewProj_orbit hp s t)
    (gluing.sew_free hp s t)

/-- The homeomorphism comparing the canonical sewn space with any other solution. -/
theorem sewCover_unique [CompactSpace M] [T2Space N]
    {H : Type*} [TopologicalSpace H] [MulAction FrameLifts H] {ρ : H → N}
    (hq : IsQuotientCoveringMap ρ FrameLifts)
    (g : E → H) (hg : Continuous g) (he : ∀ (q : FrameLifts) z, g (q • z) = q • g z)
    (hπ : ∀ z, ρ (g z) = gluing.quotientMap (π z)) (hglue : g s.val = g t.val) :
    ∃! e : gluing.Sewn hp s t ≃ₜ H, (∀ z, e (gluing.sewMap hp s t z) = g z) ∧
      (∀ z, ρ (e z) = gluing.sewProj hp s t z) ∧
      (∀ (q : FrameLifts) z, e (q • z) = q • e z) := by
  let : CompactSpace E := quotientCover_compact hp
  let : T2Space H := quotientCover_t2 hq
  exact gluing.sew_unique hp s t hq g hg he hπ hglue

end Wormholes.SmoothOne.Glue
