module

public import Wormholes.BUReindex
public import Wormholes.BUTensorMap
public import Wormholes.PartialActionAlgebra

/-!
# Composition and disjoint union of reindexing arrows

Each target summand receives exactly one nonzero candidate entry. At
the selected index the entry is geometric postcomposition. The paired
boundary law identifies its tensor product with the entry of the paired
reindexing.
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
  (symmetricLaws : boundaryOps.SymmetricLaws) {X Y V X' Y' : BUSum.{w} bordisms partitionFunction traceFolds}
  (e : Y.Index ≃ X.Index) (v : ∀ j, boundaryOps.Iso (X.summand (e j)) (Y.summand j))

theorem reindex_ident (X : BUSum.{w} bordisms partitionFunction traceFolds) :
    reindex (X := X) (Y := X) symmetricLaws (Equiv.refl X.Index) (fun i => boundaryOps.ident (X.summand i)) =
      𝟙 X := by
  apply arrow_ext
  intro A x
  apply lp.ext
  funext i
  exact symmetricLaws.ketBoundaryIsos.postUnitary_id partitionFunction (boundaryOps.ident (X.summand i))
    symmetricLaws.posts.ident (x i)

theorem reindex_comp (e' : V.Index ≃ Y.Index) (v' : ∀ j, boundaryOps.Iso (Y.summand (e' j)) (V.summand j)) :
    reindex symmetricLaws e v ≫ reindex symmetricLaws e' v' =
      reindex (X := X) (Y := V) symmetricLaws (e'.trans e) (fun j => boundaryOps.comp (v' j) (v (e' j))) := by
  apply arrow_ext
  intro A x
  apply lp.ext
  funext j
  exact (symmetricLaws.ketBoundaryIsos.postUnitary_mul partitionFunction (v' j)
    (v (e' j)) _ (symmetricLaws.posts.comp _ _) (x (e (e' j)))).symm

theorem reindex_entry (j : Y.Index) :
    (entry (reindex symmetricLaws e v) (e j) j).val = symmetricLaws.ketBoundaryIsos.postFamily
      partitionFunction (v j) := by
  funext A
  apply ContinuousLinearMap.ext
  intro x
  rw [entry_apply, reindex_apply, lp.single_apply_self, symmetricLaws.ketBoundaryIsos.postFamily_apply]

theorem reindex_entry_ne {i : X.Index} {j : Y.Index} (h : e j ≠ i) :
    (entry (reindex symmetricLaws e v) i j).val = 0 := by
  funext A
  apply ContinuousLinearMap.ext
  intro x
  rw [entry_apply, reindex_apply, lp.single_apply_ne _ _ _ h, map_zero]
  rfl

theorem tensorMap_reindex (e' : Y'.Index ≃ X'.Index)
    (v' : ∀ j, boundaryOps.Iso (X'.summand (e' j)) (Y'.summand j)) :
    tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
      (reindex symmetricLaws e v) (reindex symmetricLaws e' v') =
      reindex (X := tensor disjointUnion X X') (Y := tensor disjointUnion Y Y') symmetricLaws
        (Equiv.prodCongr e e')
        (fun p => boundaryOps.pair (v p.1) (v' p.2)) := by
  symm
  apply tensorMap_unique
  intro i j k l
  by_cases hi : e k = i
  · subst i
    by_cases hj : e' l = j
    · subst j
      rw [reindex_entry symmetricLaws e v, reindex_entry symmetricLaws e'
        v', ← symmetricLaws.ketBoundaryIsos.postFamily_pair partitionFunction
        symmetricLaws.glue traceFolds symmetricLaws.posts symmetricLaws.coherent]
      exact reindex_entry (X := tensor disjointUnion X X') (Y := tensor disjointUnion Y Y') symmetricLaws
        (Equiv.prodCongr e e')
        (fun p => boundaryOps.pair (v p.1) (v' p.2)) (k,l)
    · have hn : Equiv.prodCongr e e' (k,l) ≠ (e k,j) := fun a => hj (congrArg Prod.snd a)
      rw [reindex_entry_ne symmetricLaws _ _ hn, reindex_entry_ne symmetricLaws e' v' hj]
      funext A
      simp [TensorData.PartialComposition.product, TensorData.PartialComposition.legR_zero]
  · have hn : Equiv.prodCongr e e' (k,l) ≠ (i,j) := fun a => hi (congrArg Prod.fst a)
    rw [reindex_entry_ne symmetricLaws _ _ hn, reindex_entry_ne symmetricLaws e v hi]
    funext A
    simp [TensorData.PartialComposition.product, TensorData.PartialComposition.legL_zero]

end Wormholes.TracePairingData.BUSum
