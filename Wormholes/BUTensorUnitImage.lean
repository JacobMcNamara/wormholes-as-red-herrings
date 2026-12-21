module

public import Wormholes.BUOverlapSummands
public import Wormholes.BUTensorUnitComposition
public import Wormholes.BUTensorUnitMultiplicity
public import Wormholes.PreparationNorm

/-!
# Composition through ∅

Composition defines an isometry ⟨⟨∅ | B⟩⟩ ⊗ ⟨⟨A | ∅⟩⟩ → ⟨⟨A | B⟩⟩.
Its image is the ∅-sector, independently of the choice of sector
representatives.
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

variable (spatial : bordisms.SpatialData)

theorem throughEmpty_inner (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    (x x' : bordisms.HSHom partitionFunction spatial.empty B) (y y' : bordisms.HSHom partitionFunction A
      spatial.empty) :
    inner ℂ (compose partitionFunction traceFolds A spatial.empty B x y)
      (compose partitionFunction traceFolds A spatial.empty B x' y') =
      inner ℂ x x' * inner ℂ y y' := by
  rw [← ContinuousLinearMap.adjoint_inner_right, compose_adjoint, ← compose_assoc,
    spatial.dagger_compose_preparation, map_smul, smul_apply, inner_smul_right]
  unfold SpatialData.emptyKet
  rw [spatial.unit_left]

/-- The isometry induced by composition through ∅. -/
def throughEmpty (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    (A B : Obj) :
    HilbertTensor (bordisms.HSHom partitionFunction spatial.empty B) (bordisms.HSHom partitionFunction A
      spatial.empty) →ₗᵢ[ℂ] bordisms.HSHom partitionFunction A B :=
  HilbertTensor.inclusion (fun x y => compose partitionFunction traceFolds A spatial.empty B x y)
    (throughEmpty_inner spatial partitionFunction traceFolds)

theorem throughEmpty_pure (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    (x : bordisms.HSHom partitionFunction spatial.empty B) (y : bordisms.HSHom partitionFunction A
      spatial.empty) :
    throughEmpty spatial partitionFunction traceFolds A B (HilbertTensor.pure x y) =
      compose partitionFunction traceFolds A spatial.empty B x y :=
  HilbertTensor.inclusion_pure (fun x y => compose partitionFunction traceFolds A spatial.empty B x y)
    (throughEmpty_inner spatial partitionFunction traceFolds) x y

/-- Every morphism from the representative of the ∅-sector to B
comes from a state in ℋ_B via the chosen isomorphism with ∅. -/
theorem unitLeg_exists (f : ProjectorHomFromSector sectors (sectors.unitIndex spatial) B) :
    ∃ x : bordisms.HSHom partitionFunction spatial.empty B, (sectors.unitIso spatial).hom ≫
      regularArrow partitionFunction traceFolds x = f := by
  let t := (sectors.unitIso spatial).inv ≫ f
  refine ⟨unitEvaluation spatial partitionFunction traceFolds B t, ?_⟩
  have h : regularArrow partitionFunction traceFolds (unitEvaluation spatial partitionFunction traceFolds B
    t) = t :=
    (unitEvaluation spatial partitionFunction traceFolds B).symm_apply_apply t
  rw [h]
  exact (sectors.unitIso spatial).hom_inv_id_assoc f

theorem unitSector_pure_set (A B : Obj) :
    {pairHalfERBridges sectors cylinders A B (sectors.unitIndex spatial) x y |
      (x : HomFromSector.{w} sectors cylinders (sectors.unitIndex spatial) B)
        (y : HomToSector.{w} sectors cylinders (sectors.unitIndex spatial) A)} =
    {compose partitionFunction traceFolds A spatial.empty B x y | (x : bordisms.HSHom partitionFunction
      spatial.empty B) (y : bordisms.HSHom partitionFunction A spatial.empty)} := by
  ext z
  constructor
  · rintro ⟨x, y, rfl⟩
    obtain ⟨a, ha⟩ := unitLeg_exists sectors spatial (compressFromSector sectors cylinders x)
    obtain ⟨b, hb⟩ := unitLeg_exists sectors spatial (compressToSectorDagger sectors cylinders y)
    refine ⟨a, bordisms.dagger partitionFunction b, ?_⟩
    rw [← unitSectorBridge_compose sectors cylinders spatial, regularArrow_dagger, imageDagger_invol, ha, hb]
    rfl
  · rintro ⟨x, y, rfl⟩
    obtain ⟨a, ha⟩ := compressFromSector_surjective.{w} sectors cylinders (sectors.unitIndex spatial) B
      ((sectors.unitIso spatial).hom ≫ regularArrow partitionFunction traceFolds x)
    obtain ⟨b, hb⟩ := compressToSectorDagger_surjective.{w} sectors cylinders (sectors.unitIndex spatial) A
      ((sectors.unitIso spatial).hom ≫ imageDagger partitionFunction traceFolds (regularArrow partitionFunction
        traceFolds y))
    refine ⟨a, b, ?_⟩
    rw [pairHalfERBridges, ha, hb, unitSectorBridge_compose]

/-- The two isometries have the same range in the completed overlap. -/
theorem unitSector_range (A B : Obj) :
    (overlapInclusion.{w} sectors cylinders A B (sectors.unitIndex spatial)).toLinearMap.range =
      (throughEmpty spatial partitionFunction traceFolds A B).toLinearMap.range := by
  rw [overlapInclusion_range, unitSector_pure_set, HilbertTensor.range_eq_closedSpan]
  simp only [throughEmpty_pure]

end Wormholes.TracePairingData.CBU
