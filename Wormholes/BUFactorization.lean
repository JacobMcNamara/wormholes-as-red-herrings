module

public import Wormholes.BUDisjointSurjectivity
public import Wormholes.BUDisjointTransport
public import Wormholes.BUOneSector

/-!
# ER = EPR and the ∅-sector

The maps ℋ_B ⊗ ℋ_C → ℋ_{B ⊔ C} induced by disjoint union are unitary
for all B and C precisely when K ↦ K ⊗ ∅ gives an equivalence
Hilb ≃ 𝒞_BU (Theorem 5.3, (5.15)).
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

open BoundaryOps

universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (gluing : boundaryOps.Gluing) (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (unitorLaws :
    boundaryOps.UnitorLaws) (postLaws : boundaryOps.PostLaws)
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)

/-- The paper's condition on the actual comparison maps on all pairs.
Each map is already an isometry. -/
def ER_eq_EPR (partitionFunction : PartitionFunction reflection) : Prop :=
  ∀ B C, Function.Surjective (disjointIsometry gluing ketBoundaryIsos partitionFunction B C)

/-- The unitary under the factorization condition is the canonical map. -/
def disjointUnitary (h : ER_eq_EPR gluing ketBoundaryIsos partitionFunction) (B C : Obj) :
    HilbertTensor (partitionFunction.kernel B).Hilbert (partitionFunction.kernel C).Hilbert ≃ₗᵢ[ℂ]
      (partitionFunction.kernel (disjointUnion.obj B C)).Hilbert :=
  LinearIsometryEquiv.ofSurjective _ (h B C)

theorem disjointUnitary_ket (h : ER_eq_EPR gluing ketBoundaryIsos partitionFunction) {B C : Obj}
    (M : reflection.Filling B)
    (N : reflection.Filling C) :
    disjointUnitary gluing ketBoundaryIsos h B C (HilbertTensor.pure ((partitionFunction.kernel B).ket M)
      ((partitionFunction.kernel C).ket N)) =
      (partitionFunction.kernel (disjointUnion.obj B C)).ket (disjointFilling boundaryOps M N) :=
  disjointIsometry_ket gluing ketBoundaryIsos partitionFunction M N

include unitorLaws postLaws

/-- A double conjugate is related to the original boundary by the
specified geometric isomorphism. No strict object equality is used. -/
theorem factorization_iff_single_sector :
    ER_eq_EPR gluing ketBoundaryIsos partitionFunction ↔ Subsingleton sectors.Index := by
  rw [← ketTensor_surjective_iff_single_sector gluing ketBoundaryIsos unitorLaws sectors]
  constructor
  · exact fun h A B => h B (kets.bar A)
  · intro h B C
    exact disjointIsometry_surjective_of_iso gluing ketBoundaryIsos postLaws partitionFunction B
      (boundaryOps.double C) (h (kets.bar C) B)

/-- ER = EPR is equivalent to 𝒞_BU ≃ Hilb (§5.2). Here the functor
Hilb ⥤ 𝒞_BU sends K to K ⊗ ∅. Its inverse takes the ∅-sector
Hilbert space. -/
theorem factorization_iff_unitSector_equivalence :
    ER_eq_EPR gluing ketBoundaryIsos partitionFunction ↔ (ketFunctor.{max v r t} sectors cylinders
      (sectors.unitIndex spatial)).IsEquivalence :=
  (factorization_iff_single_sector gluing ketBoundaryIsos unitorLaws postLaws sectors).trans
    (ketFunctor_isEquivalence_iff.{t} sectors cylinders (sectors.unitIndex spatial)).symm

end Wormholes.TracePairingData.CBU
