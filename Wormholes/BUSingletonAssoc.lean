module

public import Wormholes.BUTensorEmbedding
public import Wormholes.BUTensorSumIso
public import Wormholes.BUTensorGlue
public import Wormholes.BUReindexTensor

/-!
# Associativity and exchange for one-term sums

Collapsing the singleton indices before or after reassociation and
exchange gives the same operator, including on the full regular spaces.
The action of paired identities follows from the product of identities.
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
  (symmetricLaws : boundaryOps.SymmetricLaws)

private theorem post_pair_ident (traceFolds : bordisms.TraceFolds) (A B X : Obj)
    (x : bordisms.HSHom partitionFunction X (disjointUnion.obj A B)) :
    symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.pair (boundaryOps.ident A)
      (boundaryOps.ident B)) x = x := by
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.pair (boundaryOps.ident A)
    (boundaryOps.ident B)) X x = x
  rw [symmetricLaws.ketBoundaryIsos.postFamily_pair partitionFunction symmetricLaws.glue traceFolds
    symmetricLaws.posts symmetricLaws.coherent,
    symmetricLaws.ketBoundaryIsos.postFamily_ident partitionFunction symmetricLaws.posts,
      symmetricLaws.ketBoundaryIsos.postFamily_ident partitionFunction symmetricLaws.posts,
    symmetricLaws.ketBoundaryIsos.partialComposition.product_id partitionFunction A B]
  rfl

theorem tensorSingleton_swap (A B : CBUvN bordisms partitionFunction traceFolds) :
    tensorSwap symmetricLaws (singleton.{w} A) (singleton B) ≫ tensorSingleton symmetricLaws B A =
      tensorSingleton symmetricLaws A B ≫
        amplify (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
          (boundaryOps.swap A.obj B.obj)) := by
  apply arrow_ext
  intro X x
  apply lp.ext
  funext i
  cases i
  unfold tensorSwap tensorSingleton
  simp only [comp_apply, amplify_apply, reindex_apply,
    symmetricLaws.ketBoundaryIsos.postUnitary_id partitionFunction _ symmetricLaws.posts.ident]
  rfl

local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem tensorSingleton_assoc (A B V : CBUvN bordisms partitionFunction traceFolds) :
    tensorAssoc symmetricLaws (singleton.{w} A) (singleton B) (singleton V) ≫
        (𝟙 (singleton A) ⊠ₘ tensorSingleton symmetricLaws B V) ≫
        tensorSingleton symmetricLaws A ⟨disjointUnion.obj B.obj V.obj⟩ =
      (tensorSingleton symmetricLaws A B ⊠ₘ 𝟙 (singleton V)) ≫
        tensorSingleton symmetricLaws ⟨disjointUnion.obj A.obj B.obj⟩ V ≫
        amplify (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
          (boundaryOps.assoc A.obj B.obj V.obj)) := by
  rw [← reindex_ident symmetricLaws (singleton A), ← reindex_ident symmetricLaws (singleton V)]
  unfold tensorAssoc tensorSingleton
  erw [tensorMap_reindex, tensorMap_reindex]
  apply arrow_ext
  intro X x
  apply lp.ext
  funext i
  cases i
  simp only [comp_apply, amplify_apply, reindex_apply,
    symmetricLaws.ketBoundaryIsos.postUnitary_id partitionFunction _ symmetricLaws.posts.ident,
      post_pair_ident symmetricLaws traceFolds]
  rfl

end Wormholes.TracePairingData.BUSum
