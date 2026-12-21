module

public import Wormholes.BUOverlap
public import Wormholes.HilbertTensorImage

/-!
# The individual Hilbert summands of the geometric overlap

Each summand embeds with closed image. The inverse decomposition gives
the unique family of tensor coordinates whose images sum to a given
state, with Parseval's identity for pairs of states.
-/

@[expose] public noncomputable section

open CategoryTheory InnerProductSpace

namespace Wormholes.TracePairingData.CBU

open BoundaryOps.SymmetricLaws

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup) {i j : sectors.Index} {A B C : Obj}

open scoped Classical

abbrev overlapTensor (A B : Obj) (i : sectors.Index) :=
  HilbertTensor (HomFromSector.{w} sectors cylinders i B) (HomToSector.{w} sectors cylinders i A)

def overlapInclusion (A B : Obj) (i : sectors.Index) :
    overlapTensor.{w} sectors cylinders A B i →ₗᵢ[ℂ] bordisms.HSHom partitionFunction A B :=
  (overlapEquiv.{w} sectors cylinders A B).toLinearIsometry.comp
    { toLinearMap := lp.lsingle 2 i
      norm_map' := lp.norm_single (by norm_num) i }

theorem overlapInclusion_apply (i : sectors.Index) (t : overlapTensor.{w} sectors cylinders A B i) :
    overlapInclusion sectors cylinders A B i t = overlapEquiv sectors cylinders A B (lp.single 2 i t) := rfl

theorem overlapInclusion_pure (i : sectors.Index)
    (x : HomFromSector.{w} sectors cylinders i B) (y : HomToSector.{w} sectors cylinders i A) :
    overlapInclusion sectors cylinders A B i (HilbertTensor.pure x y) = pairHalfERBridges sectors cylinders
      A B i x y :=
  overlapEquiv_pure sectors cylinders A B i x y

theorem overlapInclusion_range (A B : Obj) (i : sectors.Index) :
    (overlapInclusion.{w} sectors cylinders A B i).toLinearMap.range =
      (Submodule.span ℂ {pairHalfERBridges sectors cylinders A B i x y |
        (x : HomFromSector.{w} sectors cylinders i B) (y : HomToSector.{w} sectors cylinders i
          A)}).topologicalClosure := by
  rw [HilbertTensor.range_eq_closedSpan]
  simp only [overlapInclusion_pure]

theorem overlapInclusion_orthogonal (h : i ≠ j) (x : overlapTensor.{w} sectors cylinders A B i)
    (y : overlapTensor.{w} sectors cylinders A B j) :
    inner ℂ (overlapInclusion sectors cylinders A B i x) (overlapInclusion sectors cylinders A B j y) = 0 := by
  rw [overlapInclusion_apply, overlapInclusion_apply, LinearIsometryEquiv.inner_map_map,
    lp.inner_single_left, lp.single_apply_ne _ _ _ h, inner_zero_right]

theorem overlap_hasSum (x : overlapSum.{w} sectors cylinders A B) :
    HasSum (fun i => overlapInclusion sectors cylinders A B i (x i)) (overlapEquiv sectors cylinders A B x) :=
  (overlapEquiv sectors cylinders A B).toLinearIsometry.toContinuousLinearMap.hasSum
    (lp.hasSum_single ENNReal.ofNat_ne_top x)

theorem overlap_unique (z : bordisms.HSHom partitionFunction A B) :
    ∃! x : overlapSum.{w} sectors cylinders A B, HasSum (fun i => overlapInclusion sectors cylinders A B i
      (x i)) z := by
  refine ⟨(overlapEquiv.{w} sectors cylinders A B).symm z, ?_, ?_⟩
  · simpa only [LinearIsometryEquiv.apply_symm_apply] using
      overlap_hasSum sectors cylinders ((overlapEquiv.{w} sectors cylinders A B).symm z)
  · intro x hx
    exact (overlapEquiv sectors cylinders A B).eq_symm_apply.mpr ((overlap_hasSum sectors cylinders x).unique hx)

theorem overlap_parseval (z z' : bordisms.HSHom partitionFunction A B) :
    HasSum (fun i => inner ℂ (((overlapEquiv.{w} sectors cylinders A B).symm z) i)
      (((overlapEquiv.{w} sectors cylinders A B).symm z') i)) (inner ℂ z z') := by
  simpa only [LinearIsometryEquiv.inner_map_map] using
    lp.hasSum_inner (𝕜 := ℂ) ((overlapEquiv.{w} sectors cylinders A B).symm z)
      ((overlapEquiv.{w} sectors cylinders A B).symm z')

end Wormholes.TracePairingData.CBU
