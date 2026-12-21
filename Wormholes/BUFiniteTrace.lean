module

public import Wormholes.BUFiniteConjugateEquations
public import Wormholes.BUResolvedCyclic

/-!
# The complex trace of a finite object

Close the endomorphism against the canonical coevaluation. Simplicity of the unit
extracts a scalar. On positive endomorphisms this recovers the finite
value of the extended trace.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 155000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

variable (hx : IsFiniteDimensional cylinders X)

private theorem unit_scalar (h : IsSector W) (v : W ⟶ W) :
    v = sectorCoeff h (𝟙 W) (𝟙 W) v • 𝟙 W := by
  rw [sectorCoeff_apply, ← sectorGram_spec, dagger_id, Category.comp_id, Category.id_comp]

/-- The complex linear trace given by the right coevaluation and its adjoint. -/
def finiteTrace : (X ⟶ X) →ₗ[ℂ] ℂ where
  toFun f := sectorCoeff (tensorUnit_simple.{w} cylinders spatial partitionFunction traceFolds) (𝟙 _) (𝟙 _)
    (finiteCoev symmetricLaws unitorLaws hx ≫ (f ⊠ₘ 𝟙 _) ≫ dagger (finiteCoev symmetricLaws unitorLaws hx))
  map_add' f g := by
    rw [tensorMap_add_left, Preadditive.add_comp, Preadditive.comp_add, map_add]
  map_smul' c f := by
    rw [tensorMap_smul_left, Linear.smul_comp, Linear.comp_smul, map_smul]
    rfl

theorem finiteTrace_spec (f : X ⟶ X) :
    finiteCoev symmetricLaws unitorLaws hx ≫ (f ⊠ₘ 𝟙 _) ≫ dagger (finiteCoev symmetricLaws unitorLaws hx) =
      finiteTrace symmetricLaws unitorLaws hx f • 𝟙 (tensorUnit spatial partitionFunction traceFolds) :=
  unit_scalar (tensorUnit_simple cylinders spatial partitionFunction traceFolds) _

theorem finiteTrace_other (f : X ⟶ X) :
    finiteEvAdjoint symmetricLaws unitorLaws twistLaws hx ≫ (𝟙 _ ⊠ₘ f) ≫ dagger (finiteEvAdjoint symmetricLaws
      unitorLaws twistLaws hx) =
      finiteTrace symmetricLaws unitorLaws hx f • 𝟙 (tensorUnit spatial partitionFunction traceFolds) := by
  rw [← finiteCoev_balance, finiteTrace_spec]

theorem finiteTrace_cyclic (hy : IsFiniteDimensional cylinders Y) (f : X ⟶ Y) (g : Y ⟶ X) :
    finiteTrace symmetricLaws unitorLaws hx (f ≫ g) = finiteTrace symmetricLaws unitorLaws hy (g ≫ f) := by
  apply smul_left_injective ℂ (tensorUnit_simple.{w} cylinders spatial partitionFunction traceFolds).1
  dsimp only
  rw [← finiteTrace_spec, ← finiteTrace_spec]
  let _ := finiteOccurrences hx
  let _ := finiteOccurrences hy
  unfold finiteCoev
  exact SectorResolution.resolvedCoev_cyclic symmetricLaws unitorLaws _ _ f g

theorem finiteTrace_dagger (f : X ⟶ X) :
    finiteTrace symmetricLaws unitorLaws hx (dagger f) = star (finiteTrace symmetricLaws unitorLaws hx f) := by
  apply smul_left_injective ℂ (tensorUnit_simple.{w} cylinders spatial partitionFunction traceFolds).1
  have he := congrArg dagger (finiteTrace_spec symmetricLaws unitorLaws hx f)
  rw [dagger_smul, dagger_id] at he
  dsimp only
  rw [← he, ← finiteTrace_spec]
  let _ := finiteOccurrences hx
  unfold finiteCoev
  exact SectorResolution.resolvedCoev_dagger symmetricLaws unitorLaws _ f

open scoped EndOrder

theorem finiteTrace_positive {f : X ⟶ X} (hf : 0 ≤ End.of f) :
    finiteTrace symmetricLaws unitorLaws hx f = ((positiveTrace cylinders f).toReal : ℂ) := by
  apply smul_left_injective ℂ (tensorUnit_simple.{w} cylinders spatial partitionFunction traceFolds).1
  exact (finiteTrace_spec symmetricLaws unitorLaws hx f).symm.trans (finiteCoev_trace symmetricLaws unitorLaws
    hx hf)

theorem finiteTrace_id : finiteTrace symmetricLaws unitorLaws hx (𝟙 X) = ((dimension cylinders X).toReal : ℂ) :=
  finiteTrace_positive symmetricLaws unitorLaws hx (f := 𝟙 X) (show 0 ≤ (1 : End X) from zero_le_one)

theorem finiteTrace_square_eq_zero_iff (f : X ⟶ Y) :
    finiteTrace symmetricLaws unitorLaws hx (f ≫ dagger f) = 0 ↔ f = 0 := by
  rw [finiteTrace_positive symmetricLaws unitorLaws hx (nonneg_dagger_square f), Complex.ofReal_eq_zero,
    ENNReal.toReal_eq_zero_iff, or_iff_left (hx.positiveTrace_ne_top (nonneg_dagger_square f)),
    positiveTrace_square_eq_zero_iff]

end Wormholes.TracePairingData.CBU
