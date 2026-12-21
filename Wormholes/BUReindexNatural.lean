module

public import Wormholes.BUReindex
public import Wormholes.BUGeneration
public import Wormholes.BUTensorMap

/-!
# Naturality of reindexing arrows

Naturality reduces to the squares for individual geometric summands. The
components of a tensor map are the geometric products of its two entries.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BUSum

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {X X' Y Y' : BUSum.{w} bordisms partitionFunction traceFolds}

/-- A matrix entry viewed as an arrow between the underlying geometric objects. -/
abbrev component (f : X ⟶ Y) (i : X.Index) (j : Y.Index) :
    X.summandObject i ⟶ Y.summandObject j :=
  entry f i j

theorem reindex_natural (symmetricLaws : boundaryOps.SymmetricLaws)
    (e : Y.Index ≃ X.Index) (v : ∀ j, boundaryOps.Iso (X.summand (e j)) (Y.summand j))
    (e' : Y'.Index ≃ X'.Index) (v' : ∀ k, boundaryOps.Iso (X'.summand (e' k)) (Y'.summand k))
    (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ j k, component f (e j) (e' k) ≫ symmetricLaws.ketBoundaryIsos.postArrow partitionFunction
      symmetricLaws.glue traceFolds (v' k) =
      symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds (v j) ≫
        component g j k) :
    f ≫ reindex symmetricLaws e' v' = reindex symmetricLaws e v ≫ g := by
  apply entry_ext
  intro i k
  obtain ⟨j, rfl⟩ := e.surjective i
  apply Subtype.ext
  funext A
  apply ContinuousLinearMap.ext
  intro x
  rw [entry_apply, entry_apply, comp_apply, comp_apply, reindex_apply, reindex_single]
  exact congrArg (fun t : X.summandObject (e j) ⟶ Y'.summandObject k => t.val A x) (h j k)

theorem component_tensorMap (partialComposition : disjointUnion.PartialComposition) (cylinders :
    bordisms.CylinderSemigroup) (gluing : partialComposition.Gluing)
    (f : X ⟶ X') (g : Y ⟶ Y')
    (i : X.Index) (j : Y.Index) (k : X'.Index) (l : Y'.Index) :
    component (tensorMap partialComposition cylinders gluing f g) (i,j) (k,l) =
      partialComposition.vNTensorMap partitionFunction traceFolds cylinders gluing (component f i k)
        (component g j l) :=
  Subtype.ext (tensorMap_entry partialComposition cylinders gluing f g i j k l)

end Wormholes.TracePairingData.BUSum
