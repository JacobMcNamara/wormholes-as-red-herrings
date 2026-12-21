module

public import Wormholes.BUBarSquareTensorCorner
public import Wormholes.BUBarSquareTensorSums

/-!
# Testing the tensor equation for double conjugation

The criterion compares two cylinder kets with changed boundary
identifications at positive parameters. Equality is tested in the
Hilbert space, after quotienting by the null space.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)
  (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds)
  (μ : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar A) (kets.bar B)) (kets.bar (disjointUnion.obj A B)))
  (hμ : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (μ B V) (boundaryOps.pre (μ A C) (disjointUnion.pair (symmetricLaws.glue.conj f)
      (symmetricLaws.glue.conj g))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

include hμ in
/-- On a positive cylinder the inverse output relabeling is the
corresponding input relabeling on the disjoint union. -/
theorem inverse_tensor_cylinder (A B : Obj) {t : ℝ} (ht : 0 < t) :
    (symmetricLaws.ketBoundaryIsos.postEquiv (μ A B)).symm (cylinders.cyl (kets.bar (disjointUnion.obj A B)) t) =
      boundaryOps.pre (μ A B) (cylinders.cyl (disjointUnion.obj (kets.bar A) (kets.bar B)) t) := by
  apply (symmetricLaws.ketBoundaryIsos.postEquiv (μ A B)).injective
  rw [Equiv.apply_symm_apply, symmetricLaws.ketBoundaryIsos.postEquiv_apply, ← symmetricLaws.glue.cylinder
    _ _ ht,
    symmetricLaws.coherent.cylinder _ _ t ht, symmetricLaws.coherent.cylinder _ _ t
      ht, ← symmetricLaws.glue.cylinder A t ht,
    ← symmetricLaws.glue.cylinder B t ht, hμ]

/-- The tensor equation on every object is equivalent to its label test. -/
theorem tensorDoublePath_iff_manifolds :
    (∀ X Y : CBU.{w} bordisms partitionFunction traceFolds,
      tensorDoublePath symmetricLaws unitorLaws partitionFunction traceFolds μ hμ X Y =
        geometricBarComponent symmetricLaws unitorLaws (X ⊠ Y)) ↔
      DoubleTensorCompatible symmetricLaws unitorLaws partitionFunction traceFolds μ :=
  (tensorDoublePath_iff_sums symmetricLaws unitorLaws partitionFunction traceFolds μ hμ).trans
    (barSumTensor_square_iff symmetricLaws unitorLaws partitionFunction traceFolds μ)

/-- A necessary and sufficient condition entirely on the original cylinder kets. -/
theorem tensorDoublePath_iff_kets :
    (∀ X Y : CBU.{w} bordisms partitionFunction traceFolds,
      tensorDoublePath symmetricLaws unitorLaws partitionFunction traceFolds μ hμ X Y =
        geometricBarComponent symmetricLaws unitorLaws (X ⊠ Y)) ↔
    ∀ A B t, 0 < t →
      bordisms.ket partitionFunction (boundaryOps.pre (boundaryOps.double (disjointUnion.obj A B))
        (boundaryOps.post (doubleTensorPost μ A B) (cylinders.cyl (disjointUnion.obj A B) t))) =
      bordisms.ket partitionFunction (symmetricLaws.glue.conj (boundaryOps.pre (μ A B)
        (cylinders.cyl (disjointUnion.obj (kets.bar A) (kets.bar B)) t))) := by
  rw [tensorDoublePath_iff_manifolds, doubleTensorCompatible_iff_kets]
  refine forall_congr' fun A => forall_congr' fun B => forall_congr' fun t =>
    forall_congr' fun ht => ?_
  rw [inverse_tensor_cylinder symmetricLaws μ hμ A B ht]

end Wormholes.TracePairingData.CBU
