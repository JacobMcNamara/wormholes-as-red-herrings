module

public import Wormholes.BUTensorGrouping
public import Wormholes.BoundaryMultiplier
public import Wormholes.SectorDimension

/-!
# Reindexing a Hilbert sum along boundary identifications

A bijection of summands and compatible boundary identifications induce
a unitary arrow. At every incoming boundary the action is the sum of
the corresponding geometric postcomposition unitaries.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BUSum

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (symmetricLaws : boundaryOps.SymmetricLaws) {X Y : BUSum.{w} bordisms partitionFunction traceFolds}
  (e : Y.Index ≃ X.Index) (v : ∀ j, boundaryOps.Iso (X.summand (e j)) (Y.summand j))

/-- The unitary at the incoming boundary `A`. -/
def reindexUnitary (A : Obj) : X.overlapSpace A ≃ₗᵢ[ℂ] Y.overlapSpace A :=
  lpReindexUnitary
    (E := fun i => bordisms.HSHom partitionFunction A (X.summand i))
    (F := fun j => bordisms.HSHom partitionFunction A (Y.summand j))
    e (fun j => symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (v j))

/-- The arrow induced by compatible identifications of the summands. -/
def reindex : X ⟶ Y :=
  mkHom (X := X) (Y := Y) (M := 1)
    (fun A => (reindexUnitary symmetricLaws e v A).toContinuousLinearEquiv.toContinuousLinearMap)
    (fun A => (reindexUnitary symmetricLaws e v A).toLinearIsometry.norm_toContinuousLinearMap_le)
    (by
      intro A B V hV x
      apply lp.ext
      funext j
      exact (symmetricLaws.ketBoundaryIsos.postFamily_mem partitionFunction symmetricLaws.glue traceFolds
        (v j)).2 V hV (x (e j)))

theorem reindex_apply (A : Obj) (x : X.overlapSpace A) (j : Y.Index) :
    (reindex symmetricLaws e v).val A x j = symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (v j)
      (x (e j)) := rfl

theorem dagger_reindex_at (A : Obj) (y : Y.overlapSpace A) :
    (dagger (reindex symmetricLaws e v)).val A y = (reindexUnitary symmetricLaws e v A).symm y :=
  DFunLike.congr_fun (reindexUnitary symmetricLaws e v A).adjoint_eq_symm y

theorem dagger_reindex_apply (A : Obj) (y : Y.overlapSpace A) (j : Y.Index) :
    (dagger (reindex symmetricLaws e v)).val A y (e j) = (symmetricLaws.ketBoundaryIsos.postUnitary
      partitionFunction A (v j)).symm (y j) := by
  apply (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (v j)).injective
  rw [← reindex_apply symmetricLaws e v A, dagger_reindex_at, LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (fun z : Y.overlapSpace A => z j) ((reindexUnitary symmetricLaws e v A).apply_symm_apply y)

@[simp] theorem reindex_dagger :
    reindex symmetricLaws e v ≫ dagger (reindex symmetricLaws e v) = 𝟙 X := by
  apply arrow_ext
  intro A x
  rw [comp_apply, dagger_reindex_at, id_apply]
  exact (reindexUnitary symmetricLaws e v A).symm_apply_apply x

@[simp] theorem dagger_reindex :
    dagger (reindex symmetricLaws e v) ≫ reindex symmetricLaws e v = 𝟙 Y := by
  apply arrow_ext
  intro A y
  rw [comp_apply, dagger_reindex_at, id_apply]
  exact (reindexUnitary symmetricLaws e v A).apply_symm_apply y

theorem reindex_single (A : Obj) (j : Y.Index) (x : bordisms.HSHom partitionFunction A (X.summand (e j))) :
    (reindex symmetricLaws e v).val A (lp.single 2 (e j) x) =
      lp.single 2 j (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (v j) x) := by
  apply lp.ext
  funext k
  rw [reindex_apply]
  by_cases hk : k = j
  · subst k
    rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ (e.injective.ne hk), lp.single_apply_ne _ _ _ hk, map_zero]

end Wormholes.TracePairingData.BUSum
