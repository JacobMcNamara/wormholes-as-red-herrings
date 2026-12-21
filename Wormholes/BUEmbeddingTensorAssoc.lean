module

public import Wormholes.BUSingletonAssoc
public import Wormholes.BUTensorSummandMaps
public import Wormholes.BUTensorCornerIso

/-!
# Associativity of the embedding tensor comparison

The two composites on embedded geometric objects are restrictions of
the corresponding composites on singleton sums. The final comparison
is the geometric associator acting by postcomposition.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 50000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)

theorem ambient_embeddingMap {A B : CBUvN bordisms partitionFunction traceFolds} (f : A ⟶ B) :
    AmbientMap (embedding.{w}.map f) (BUSum.amplify f) :=
  AmbientMap.self (embedding.{w}.map f)

attribute [local irreducible] CBU.instCategory BUSum.instCategory

local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing

theorem embeddingTensor_assoc (A B V : CBUvN bordisms partitionFunction traceFolds) :
    (tensorAssoc symmetricLaws (embedding.{w}.obj A) (embedding.obj B) (embedding.obj V)).hom ≫
        (𝟙 (embedding.obj A) ⊠ₘ (embeddingTensor symmetricLaws B V).hom) ≫
        (embeddingTensor symmetricLaws A ⟨disjointUnion.obj B.obj V.obj⟩).hom =
      ((embeddingTensor symmetricLaws A B).hom ⊠ₘ 𝟙 (embedding.obj V)) ≫
        (embeddingTensor symmetricLaws ⟨disjointUnion.obj A.obj B.obj⟩ V).hom ≫
        embedding.map (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
          (boundaryOps.assoc A.obj B.obj V.obj)) := by
  have l₁ := ambient_tensorAssoc symmetricLaws (embedding.{w}.obj A) (embedding.obj B) (embedding.obj V)
  have l₂ := (AmbientMap.id (embedding.{w}.obj A)).tensor (ambient_embeddingTensor symmetricLaws B V)
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
  have l₃ := ambient_embeddingTensor.{w} symmetricLaws A ⟨disjointUnion.obj B.obj V.obj⟩
  have r₁ := (ambient_embeddingTensor.{w} symmetricLaws A B).tensor (AmbientMap.id (embedding.obj V))
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
  have r₂ := ambient_embeddingTensor.{w} symmetricLaws ⟨disjointUnion.obj A.obj B.obj⟩ V
  have r₃ := ambient_embeddingMap.{w}
    (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
      (boundaryOps.assoc A.obj B.obj V.obj))
  exact (l₁.comp (l₂.comp l₃)).eq (r₁.comp (r₂.comp r₃)) (BUSum.tensorSingleton_assoc symmetricLaws A B V)

end Wormholes.TracePairingData.CBU
