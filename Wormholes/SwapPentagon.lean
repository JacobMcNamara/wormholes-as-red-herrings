module

public import Wormholes.DualizeFirstOutputTensor
public import Wormholes.RestrictedNaturality

/-!
# The swap square from associator coherence

The associator pentagon, together with naturality, makes exchange of the
first two factors compatible with reassociation of a trailing spectator.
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

/-- The associator pentagon on projection objects with Hilbert witnesses. -/
def AssocPentagon : Prop :=
  ∀ {A B C E : ProjectorImage bordisms partitionFunction traceFolds}
    (a : A.HSProjector) (b : B.HSProjector) (c : C.HSProjector) (e : E.HSProjector),
    (symmetricLaws.assocIso (symmetricLaws.prodHSProjector a b) c e).hom ≫
      (symmetricLaws.assocIso a b (symmetricLaws.prodHSProjector c e)).hom =
    symmetricLaws.tensorMap (symmetricLaws.assocIso a b c).hom (𝟙 E) ≫
      (symmetricLaws.assocIso a (symmetricLaws.prodHSProjector b c) e).hom ≫
        symmetricLaws.tensorMap (𝟙 A) (symmetricLaws.assocIso b c e).hom

variable {A B C E : ProjectorImage bordisms partitionFunction traceFolds}
  (a : A.HSProjector) (b : B.HSProjector) (c : C.HSProjector) (e : E.HSProjector)

@[reassoc]
theorem assocPentagon_right (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)) :
    symmetricLaws.tensorMap (symmetricLaws.assocIso a b c).hom (𝟙 E) ≫
      (symmetricLaws.assocIso a (symmetricLaws.prodHSProjector b c) e).hom =
    (symmetricLaws.assocIso (symmetricLaws.prodHSProjector a b) c e).hom ≫
      (symmetricLaws.assocIso a b (symmetricLaws.prodHSProjector c e)).hom ≫
        symmetricLaws.tensorMap (𝟙 A) (symmetricLaws.assocIso b c e).inv := by
  have he := congrArg (fun f => f ≫ symmetricLaws.tensorMap (𝟙 A) (symmetricLaws.assocIso b c e).inv)
    (hp a b c e)
  simpa only [tensorMap, Category.assoc, ← TensorData.PartialComposition.tensorHom_comp,
    Category.id_comp, Iso.hom_inv_id, TensorData.PartialComposition.tensorHom_id,
    Category.comp_id] using he.symm

@[reassoc]
theorem assocPentagon_left (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)) :
    (symmetricLaws.assocIso a (symmetricLaws.prodHSProjector b c) e).inv ≫
      symmetricLaws.tensorMap (symmetricLaws.assocIso a b c).inv (𝟙 E) =
    symmetricLaws.tensorMap (𝟙 A) (symmetricLaws.assocIso b c e).hom ≫
      (symmetricLaws.assocIso a b (symmetricLaws.prodHSProjector c e)).inv ≫
        (symmetricLaws.assocIso (symmetricLaws.prodHSProjector a b) c e).inv := by
  have he := congrArg (imageDagger partitionFunction traceFolds) (symmetricLaws.assocPentagon_right a b c e hp)
  simpa only [imageDagger_comp, tensorMap, TensorData.PartialComposition.dagger_tensorHom,
    imageDagger_id, symmetricLaws.assocIso_unitary, imageDagger_invol, Category.assoc]
    using he

private theorem tensorMap_comp_id {A B C E : ProjectorImage bordisms partitionFunction traceFolds}
    (f : A ⟶ B) (g : B ⟶ C) :
    symmetricLaws.tensorMap (f ≫ g) (𝟙 E) = symmetricLaws.tensorMap f (𝟙 E) ≫ symmetricLaws.tensorMap g
      (𝟙 E) := by
  simpa only [Category.id_comp] using symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp
    partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing f (𝟙 E) g (𝟙 E)

/-- The pentagon implies the square relating a head swap to a trailing
reassociation, without a further geometric axiom. -/
theorem swapSquare_of_pentagon {V W : ProjectorImage bordisms partitionFunction traceFolds}
    (v : V.HSProjector) (w : W.HSProjector)
    (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds)) :
      symmetricLaws.SwapSquare v w := by
  intro Y y
  have hn := symmetricLaws.assocIso_natural (symmetricLaws.prodHSProjector w v) y
    (symmetricLaws.dualHSProjector v)
    (symmetricLaws.prodHSProjector v w) y (symmetricLaws.dualHSProjector v) (symmetricLaws.swapIso w v).hom (𝟙 Y)
    (𝟙 (symmetricLaws.dualObj v))
  change symmetricLaws.tensorMap (symmetricLaws.tensorMap (symmetricLaws.swapIso w v).hom (𝟙 Y))
    (𝟙 (symmetricLaws.dualObj v)) ≫
      (symmetricLaws.assocIso (symmetricLaws.prodHSProjector v w) y (symmetricLaws.dualHSProjector v)).hom =
    (symmetricLaws.assocIso (symmetricLaws.prodHSProjector w v) y (symmetricLaws.dualHSProjector v)).hom ≫
      symmetricLaws.tensorMap (symmetricLaws.swapIso w v).hom (symmetricLaws.tensorMap (𝟙 Y)
        (𝟙 (symmetricLaws.dualObj v))) at hn
  simp only [tensorMap, TensorData.PartialComposition.tensorHom_id] at hn
  simp only [symmetricLaws.headSwap_hom, tensorMap_comp_id, Category.assoc]
  rw [symmetricLaws.assocPentagon_left_assoc w v y (symmetricLaws.dualHSProjector v) hp,
    symmetricLaws.assocPentagon_right v w y (symmetricLaws.dualHSProjector v) hp]
  rw [← Category.assoc
    (symmetricLaws.tensorMap (symmetricLaws.tensorMap (symmetricLaws.swapIso w v).hom (𝟙 Y))
      (𝟙 (symmetricLaws.dualObj v))), hn]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
