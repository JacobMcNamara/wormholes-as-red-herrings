module

public import Wormholes.BUHalfERBridges
public import Wormholes.BURegularVectors

/-!
# The Hartle–Hawking object and ℋ_B^∅ = ℋ_B

The empty (d−1)-manifold defines the Hartle–Hawking object ∅ ∈ 𝒞_BU,
which is simple by multiplicativity. The empty d-manifold prepares
|∅⟩ ∈ ℋ_∅. Evaluating a morphism from ∅ to B on |∅⟩ identifies
⟨⟨∅|B⟩⟩ unitarily with the universal Hilbert space ℋ_B, as in (7.59).
On bordisms the unitary sends M : ∅ → B to |M⟩.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  (cylinders : bordisms.CylinderSemigroup) (spatial : bordisms.SpatialData) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
  {B : Obj}

include cylinders in
theorem prepared_empty_simple : IsSector (prepared.{w} partitionFunction traceFolds spatial.empty) :=
  sector_of_minimal cylinders _ (spatial.empty_isMinimal partitionFunction traceFolds)

/-- On the original identity projections the inverse to evaluation at |∅⟩
is regular left multiplication by the state. -/
def unitEvaluation (B : Obj) :
    (identityProjector partitionFunction traceFolds spatial.empty ⟶ identityProjector partitionFunction
      traceFolds B) ≃ₗᵢ[ℂ]
      bordisms.HSHom partitionFunction spatial.empty B where
  toFun f := f.val spatial.empty (spatial.emptyKet partitionFunction)
  invFun x := regularArrow partitionFunction traceFolds x
  left_inv f := Subtype.ext (spatial.from_unit_eq_regular partitionFunction traceFolds f.property.1).symm
  right_inv x := spatial.unit_right partitionFunction traceFolds x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    have h := spatial.from_unit_bound_iff partitionFunction traceFolds f.property.1
    exact le_antisymm ((h _).mp (supported_norm_apply_le partitionFunction traceFolds f))
      (supported_norm_le partitionFunction traceFolds f ((h _).mpr le_rfl))

/-- Transport a linear isometric identification through the fully faithful
embedding of projection objects. -/
def projectedMultiplicityEquiv (X Y : ProjectorImage bordisms partitionFunction traceFolds)
    (h : IsSector (ofProjector.{w} X))
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (e : (X ⟶ Y) ≃ₗᵢ[ℂ] K) :
    (multiplicity h (ofProjector.{w} Y)).space ≃ₗᵢ[ℂ] K :=
  (imageHomEquiv.{w} X Y).symm.trans e

/-- The unitary ℋ_B^∅ ≃ ℋ_B of (7.59). -/
def unitMultiplicity (B : Obj) :
    (multiplicity (prepared_empty_simple.{w} cylinders spatial partitionFunction traceFolds)
      (prepared partitionFunction traceFolds B)).space ≃ₗᵢ[ℂ]
      (partitionFunction.kernel B).Hilbert :=
  projectedMultiplicityEquiv.{w} partitionFunction traceFolds (identityProjector partitionFunction traceFolds
    spatial.empty) (identityProjector partitionFunction traceFolds B)
    (prepared_empty_simple.{w} cylinders spatial partitionFunction traceFolds)
    ((unitEvaluation spatial partitionFunction traceFolds B).trans (spatial.preparationUnitary
      partitionFunction B))

theorem unitMultiplicity_symm_preparation (x : bordisms.HSHom partitionFunction spatial.empty B) :
    (unitMultiplicity.{w} cylinders spatial partitionFunction traceFolds B).symm (spatial.preparationUnitary
      partitionFunction B x) =
      imageEmbedding.{w}.map (regularArrow partitionFunction traceFolds x) :=
  congrArg (fun y : bordisms.HSHom partitionFunction spatial.empty B => imageEmbedding.{w}.map
    (regularArrow partitionFunction traceFolds y))
    ((spatial.preparationUnitary partitionFunction B).symm_apply_apply x)

theorem unitMultiplicity_regular (x : bordisms.HSHom partitionFunction spatial.empty B) :
    unitMultiplicity.{w} cylinders spatial partitionFunction traceFolds B (imageEmbedding.{w}.map
      (regularArrow partitionFunction traceFolds x)) =
      spatial.preparationUnitary partitionFunction B x := by
  apply (unitMultiplicity.{w} cylinders spatial partitionFunction traceFolds B).symm.injective
  exact ((unitMultiplicity.{w} cylinders spatial partitionFunction traceFolds B).symm_apply_apply _).trans
    (unitMultiplicity_symm_preparation.{w} cylinders spatial partitionFunction traceFolds x).symm

theorem unitMultiplicity_ket (f : bordisms.Hom spatial.empty B) :
    unitMultiplicity.{w} cylinders spatial partitionFunction traceFolds B
      (imageEmbedding.{w}.map (regularArrow partitionFunction traceFolds (bordisms.ket partitionFunction f))) =
        (partitionFunction.kernel B).ket (spatial.prepare B f) :=
  (unitMultiplicity_regular.{w} cylinders spatial partitionFunction traceFolds (bordisms.ket partitionFunction
    f)).trans (spatial.preparationUnitary_ket partitionFunction f)

end Wormholes.TracePairingData.CBU
