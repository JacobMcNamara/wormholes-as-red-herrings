module

public import Wormholes.BUOverlapSummands

/-!
# When a single sector exhausts every overlap

Each sector contributes a unit bridge at the boundary underlying its
representative. Orthogonality therefore detects every other sector if
one fixed summand already exhausts all overlaps.
-/

@[expose] public noncomputable section

open CategoryTheory InnerProductSpace

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup)

open scoped Classical

/-- The inclusion of the representative projection supplies both legs
of a unit bridge on its underlying geometric boundary. -/
theorem exists_pairHalfERBridges_norm_one (i : sectors.Index) :
    ∃ (B : Obj) (x : HomFromSector.{w} sectors cylinders i B) (y : HomToSector.{w} sectors cylinders i B),
      ‖pairHalfERBridges sectors cylinders B B i x y‖ = 1 := by
  let B := (sectors.rep i).obj
  let u : ProjectorHomFromSector sectors i B := imageι partitionFunction traceFolds (sectors.rep i)
  have hu : imageDagger partitionFunction traceFolds u = imageπ partitionFunction traceFolds (sectors.rep
    i) := by
    apply Subtype.ext
    funext E
    exact (sectors.rep i).isProjector.self E
  have hid : u ≫ imageDagger partitionFunction traceFolds u = 𝟙 (sectors.rep i) := by
    rw [hu]
    exact imageι_π partitionFunction traceFolds (sectors.rep i)
  obtain ⟨x, hx⟩ := compressFromSector_surjective.{w} sectors cylinders i B u
  obtain ⟨y, hy⟩ := compressToSectorDagger_surjective.{w} sectors cylinders i B u
  refine ⟨B, x, y, ?_⟩
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), pairHalfERBridges, hx, hy, normalizedBridge_gram, hid,
    sectors.scalar_id]
  norm_num

theorem exists_pairHalfERBridges_ne_zero (i : sectors.Index) :
    ∃ (B : Obj) (x : HomFromSector.{w} sectors cylinders i B) (y : HomToSector.{w} sectors cylinders i B),
      pairHalfERBridges sectors cylinders B B i x y ≠ 0 := by
  obtain ⟨B, x, y, h⟩ := exists_pairHalfERBridges_norm_one.{w} sectors cylinders i
  exact ⟨B, x, y, norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)⟩

/-- A fixed sector accounts for every overlap exactly when all sector
indices coincide. Only the diagonal boundary pairs are needed for necessity. -/
theorem overlapInclusion_surjective_iff (i : sectors.Index) :
    (∀ A B, Function.Surjective (overlapInclusion.{w} sectors cylinders A B i)) ↔
      Subsingleton sectors.Index := by
  constructor
  · intro h
    have hi (j : sectors.Index) : i = j := by
      by_contra hne
      obtain ⟨B, x, y, hxy⟩ := exists_pairHalfERBridges_ne_zero.{w} sectors cylinders j
      obtain ⟨t, ht⟩ := h B B (pairHalfERBridges sectors cylinders B B j x y)
      have ho := overlapInclusion_orthogonal sectors cylinders hne t (HilbertTensor.pure x y)
      rw [ht, overlapInclusion_pure] at ho
      exact hxy (inner_self_eq_zero.mp ho)
    exact ⟨fun j k => (hi j).symm.trans (hi k)⟩
  · intro h A B z
    obtain ⟨x, rfl⟩ := (overlapEquiv.{w} sectors cylinders A B).surjective z
    refine ⟨x i, ?_⟩
    rw [overlapInclusion_apply]
    apply congrArg (overlapEquiv sectors cylinders A B)
    apply lp.ext
    funext j
    obtain rfl := h.elim j i
    exact lp.single_apply_self _ _ _

end Wormholes.TracePairingData.CBU
