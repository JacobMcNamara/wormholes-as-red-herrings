module

public import Wormholes.ChangeProduct
public import Wormholes.MorphismPartialDuality

/-!
# Naturality of the comparison for a leading tensor factor

Passing from a morphism X → V ⊔ J to a morphism J → X ⊔ V̄
uses Frobenius reciprocity and the adjoint. Thus precomposition
by a morphism into X becomes postcomposition by its adjoint
tensored with 1_{V̄}.
-/

@[expose] public noncomputable section
open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (i : sectors.Index)
  {X V J O J' O' K : ProjectorImage bordisms partitionFunction traceFolds}
  (x : X.HSProjector) (v : V.HSProjector) (j : J.HSProjector) (o : O.HSProjector)
  (j' : J'.HSProjector) (o' : O'.HSProjector) (k : K.HSProjector)

theorem dualizedMorphism_natural (c : J' ⟶ J) (f : X ⟶ symmetricLaws.prod V J) :
    symmetricLaws.dualizedMorphism x v j' (f ≫ symmetricLaws.tensorMap (𝟙 V)
      (imageDagger partitionFunction traceFolds c)) =
      c ≫ symmetricLaws.dualizedMorphism x v j f := by
  simp only [dualizedMorphism, Equiv.coe_fn_mk, ← symmetricLaws.dualizeFirstOutput_post j j' v x,
    imageDagger_comp, imageDagger_invol]

theorem dualizedMorphism_symm_natural (c : J' ⟶ J) (f : J ⟶ symmetricLaws.prod X (symmetricLaws.dualObj v)) :
    (symmetricLaws.dualizedMorphism x v j').symm (c ≫ f) =
      (symmetricLaws.dualizedMorphism x v j).symm f ≫ symmetricLaws.tensorMap (𝟙 V)
        (imageDagger partitionFunction traceFolds c) := by
  apply (symmetricLaws.dualizedMorphism x v j').injective
  rw [Equiv.apply_symm_apply, symmetricLaws.dualizedMorphism_natural x v j j', Equiv.apply_symm_apply]

theorem raiseFirstTo_natural (r : symmetricLaws.prod K J ⟶ O) (r' : symmetricLaws.prod K J' ⟶ O')
    (c : J ⟶ J') (d : O ⟶ O') (h : symmetricLaws.tensorMap (𝟙 K) c ≫ r' = r ≫ d)
    (f : X ⟶ symmetricLaws.prod V J) :
    symmetricLaws.raiseFirstTo v j' k r' (f ≫ symmetricLaws.tensorMap (𝟙 V) c) =
      symmetricLaws.raiseFirstTo v j k r f ≫ symmetricLaws.tensorMap (𝟙 V) d := by
  rw [raiseFirstTo, raiseFirstTo, symmetricLaws.leftTensor_comp, Category.assoc,
    ← Category.assoc (symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.tensorMap (𝟙 V) c)),
    symmetricLaws.headSwap_natural k v j j', Category.assoc (symmetricLaws.headSwap k v j).hom,
    ← symmetricLaws.leftTensor_comp, h, symmetricLaws.leftTensor_comp, Category.assoc, Category.assoc]

theorem powerFirstTo_natural
    (r : symmetricLaws.prod (sectors.rep i) J ⟶ O) (r' : symmetricLaws.prod (sectors.rep i) J' ⟶ O')
    (c : J' ⟶ J) (d : O' ⟶ O)
    (h : symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (imageDagger partitionFunction traceFolds c) ≫ r' = r ≫
      imageDagger partitionFunction traceFolds d)
    (a n : ℕ) (f : J ⟶ symmetricLaws.mixedPower sectors i (a, n)) :
    symmetricLaws.mixedPowerMorphism sectors i o' a (n + 1)
        (symmetricLaws.powerFirstTo sectors i j' a n r' ((symmetricLaws.mixedPowerMorphism sectors i j' a
          n).symm (c ≫ f))) =
      d ≫ symmetricLaws.mixedPowerMorphism sectors i o a (n + 1)
        (symmetricLaws.powerFirstTo sectors i j a n r ((symmetricLaws.mixedPowerMorphism sectors i j a n).symm
          f)) := by
  unfold mixedPowerMorphism powerFirstTo
  rw [symmetricLaws.dualizedMorphism_symm_natural _ _ j j' c,
    symmetricLaws.raiseFirstTo_natural _ j j' (repHSProjector cylinders sectors i) r r' _ _ h]
  exact symmetricLaws.dualizedMorphism_natural (symmetricLaws.powerHSProjector sectors i (n + 1))
    (symmetricLaws.powerHSProjector sectors i a) o o' d _

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
