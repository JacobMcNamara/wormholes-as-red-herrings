module

public import Wormholes.LoweredCrossing
public import Wormholes.PowerInsertionBasis

/-!
# Exchanging two positive insertions on a single sector
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)


open MorphismDiagrams
variable {K V X J : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector)
  (v : V.HSProjector) (j : J.HSProjector) (k : K.HSProjector)
  (unitorLaws : boundaryOps.UnitorLaws) (h : symmetricLaws.HeadCoherence (partitionFunction :=
    partitionFunction) (traceFolds := traceFolds) unitorLaws)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))

/-- Tensor twice by 1_K and exchange each new factor with V. -/
def raiseTwice (f : X ⟶ symmetricLaws.prod V J) :
    symmetricLaws.prod K (symmetricLaws.prod K X) ⟶ symmetricLaws.prod V (symmetricLaws.prod K
      (symmetricLaws.prod K J)) :=
  symmetricLaws.raiseFirstTo v (symmetricLaws.prodHSProjector k j) k (𝟙 _) (symmetricLaws.raiseFirstTo v j k
    (𝟙 _) f)

include h hi in
theorem raiseTwice_swap (f : X ⟶ symmetricLaws.prod V J) :
    (symmetricLaws.headSwap k k x).hom ≫ symmetricLaws.raiseTwice v j k f =
      symmetricLaws.raiseTwice v j k f ≫ symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.headSwap k k j).hom := by
  have hz {A B : ProjectorImage bordisms partitionFunction traceFolds} :
      symmetricLaws.tensorMap (𝟙 A) (𝟙 B) = 𝟙 (symmetricLaws.prod A B) :=
    symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_id partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing _ _
  simp only [raiseTwice, raiseFirstTo, hz, Category.comp_id, symmetricLaws.leftTensor_comp, Category.assoc]
  rw [← Category.assoc, ← symmetricLaws.headSwap_natural k k x (symmetricLaws.prodHSProjector v j) f,
    Category.assoc, symmetricLaws.headSwap_braid j k k v unitorLaws h hi]

theorem headSwap_self_dagger
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B)) :
    imageDagger partitionFunction traceFolds (symmetricLaws.headSwap k k j).hom =
      (symmetricLaws.headSwap k k j).hom := by
  rw [← symmetricLaws.headSwap_unitary, symmetricLaws.headSwap_inv _ _ _ hi]

include h hi in
theorem ket_raiseTwice_swap (f : X ⟶ symmetricLaws.prod V J) :
    let a := symmetricLaws.dualizedMorphism (symmetricLaws.prodHSProjector k (symmetricLaws.prodHSProjector
      k x)) v
      (symmetricLaws.prodHSProjector k (symmetricLaws.prodHSProjector k j)) (symmetricLaws.raiseTwice v j k f)
    (symmetricLaws.headSwap k k j).hom ≫ a =
      a ≫ symmetricLaws.tensorMap (symmetricLaws.headSwap k k x).hom (𝟙 (symmetricLaws.dualObj v)) := by
  dsimp only
  let j' := symmetricLaws.prodHSProjector k (symmetricLaws.prodHSProjector k j)
  let x' := symmetricLaws.prodHSProjector k (symmetricLaws.prodHSProjector k x)
  rw [← symmetricLaws.dualizedMorphism_natural x' v j' j', symmetricLaws.headSwap_self_dagger j k hi,
    ← symmetricLaws.raiseTwice_swap x v j k unitorLaws h hi]
  simp only [dualizedMorphism, Equiv.coe_fn_mk, ← symmetricLaws.dualizeFirstOutput_pre j' v x' x',
    imageDagger_comp,
    tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id,
    symmetricLaws.headSwap_self_dagger x k hi]
  rfl

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
