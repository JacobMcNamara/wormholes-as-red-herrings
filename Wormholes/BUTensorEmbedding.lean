module

public import Wormholes.BUTensorCorner
public import Wormholes.BURestrictUnitary
public import Wormholes.BUReindexNatural

/-!
# Disjoint union on embedded geometric objects

Two one-term sums have a tensor indexed by a pair of singleton indices.
Collapsing that pair gives a unitary with identity boundary relabeling.
Its naturality identifies the tensor on the completion with the geometric
product of bounded arrows.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)
  {A B C V : CBUvN bordisms partitionFunction traceFolds}

namespace BUSum

/-- Identify the product of two singleton index sets with a singleton over the same spatial manifold. -/
def tensorSingleton (A C : CBUvN bordisms partitionFunction traceFolds) :
    tensor disjointUnion (singleton.{w} A) (singleton.{w} C) ⟶
      singleton.{w} (⟨disjointUnion.obj A.obj C.obj⟩ : CBUvN bordisms partitionFunction traceFolds) :=
  reindex (X := tensor disjointUnion (singleton.{w} A) (singleton.{w} C))
    (Y := singleton.{w} (⟨disjointUnion.obj A.obj C.obj⟩ : CBUvN bordisms partitionFunction traceFolds))
      symmetricLaws
    (Equiv.prodPUnit PUnit.{w+1}).symm (fun _ => boundaryOps.ident _)

@[simp] theorem tensorSingleton_dagger (A C : CBUvN bordisms partitionFunction traceFolds) :
    tensorSingleton.{w} symmetricLaws A C ≫ dagger (tensorSingleton symmetricLaws A C) = 𝟙 _ := by
  unfold tensorSingleton
  apply reindex_dagger

@[simp] theorem dagger_tensorSingleton (A C : CBUvN bordisms partitionFunction traceFolds) :
    dagger (tensorSingleton.{w} symmetricLaws A C) ≫ tensorSingleton symmetricLaws A C = 𝟙 _ := by
  unfold tensorSingleton
  apply dagger_reindex

theorem component_amplify (f : A ⟶ B) (i j : PUnit.{w+1}) :
    component (amplify.{w} f) i j = f := by
  cases i
  cases j
  exact compress_amplify.{w} f

theorem tensorSingleton_natural (f : A ⟶ B) (g : C ⟶ V) :
    tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
      (amplify.{w} f) (amplify.{w} g) ≫
      tensorSingleton symmetricLaws B V =
    tensorSingleton symmetricLaws A C ≫ amplify.{w}
      (symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing f g) := by
  unfold tensorSingleton
  apply reindex_natural
  intro i j
  cases i
  cases j
  rw [symmetricLaws.ketBoundaryIsos.postArrow_ident partitionFunction symmetricLaws.glue traceFolds
    symmetricLaws.posts, symmetricLaws.ketBoundaryIsos.postArrow_ident partitionFunction symmetricLaws.glue
    traceFolds symmetricLaws.posts,
    Category.comp_id, Category.id_comp]
  exact (component_tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.coherent.gluing
    (amplify.{w} f) (amplify.{w} g) PUnit.unit PUnit.unit PUnit.unit PUnit.unit).trans (by
      rw [component_amplify, component_amplify, component_amplify])

end BUSum

namespace CBU

theorem embeddingTensor_support (A C : CBUvN bordisms partitionFunction traceFolds) :
    (tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
      (embedding.{w}.obj A) (embedding.{w}.obj C)).projector = 𝟙 _ :=
  BUSum.tensorMap_id symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
    (BUSum.singleton.{w} A) (BUSum.singleton.{w} C)

/-- The tensor of the embedded geometric objects is unitarily isomorphic
to the embedding of their disjoint union. -/
def embeddingTensor (A C : CBUvN bordisms partitionFunction traceFolds) :
    tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
      (embedding.{w}.obj A) (embedding.{w}.obj C) ≅
      embedding.{w}.obj (⟨disjointUnion.obj A.obj C.obj⟩ : CBUvN bordisms partitionFunction traceFolds) := by
  refine restrictUnitary (BUSum.tensorSingleton.{w} symmetricLaws A C)
    (BUSum.tensorSingleton_dagger symmetricLaws A C) (BUSum.dagger_tensorSingleton symmetricLaws A C) ?_
  rw [embeddingTensor_support]
  exact (Category.id_comp (BUSum.tensorSingleton.{w} symmetricLaws A C)).trans (Category.comp_id _).symm

theorem embeddingTensor_unitary (A C : CBUvN bordisms partitionFunction traceFolds) :
    (embeddingTensor.{w} symmetricLaws A C).inv = dagger (embeddingTensor.{w} symmetricLaws A C).hom := rfl

theorem embeddingTensor_hom_val (A C : CBUvN bordisms partitionFunction traceFolds) :
    (embeddingTensor.{w} symmetricLaws A C).hom.val = BUSum.tensorSingleton.{w} symmetricLaws A C := by
  change (tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
      (embedding.{w}.obj A) (embedding.{w}.obj C)).projector ≫ BUSum.tensorSingleton.{w} symmetricLaws A C = _
  rw [embeddingTensor_support]
  exact Category.id_comp (BUSum.tensorSingleton.{w} symmetricLaws A C)

theorem embeddingTensor_natural (f : A ⟶ B) (g : C ⟶ V) :
    tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
      (embedding.{w}.map f) (embedding.{w}.map g) ≫
      (embeddingTensor symmetricLaws B V).hom =
    (embeddingTensor symmetricLaws A C).hom ≫
      embedding.{w}.map (symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction
        traceFolds cylinders symmetricLaws.coherent.gluing f g) := by
  apply hom_ext
  rw [comp_val, comp_val, embeddingTensor_hom_val, embeddingTensor_hom_val]
  exact BUSum.tensorSingleton_natural symmetricLaws f g

end CBU

end Wormholes.TracePairingData
