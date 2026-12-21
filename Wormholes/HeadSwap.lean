module

public import Wormholes.RestrictedNaturality
public import Wormholes.TensoratorComponents

/-!
# Swapping the first two factors with a spectator

Reassociate, swap the first two factors, and reassociate back. These
restricted isomorphisms are unitary and natural in the spectator. The
geometric inverse law for swaps makes the head swap involutive.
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
  {V W X Y : ProjectorImage bordisms partitionFunction traceFolds}
  (v : V.HSProjector) (w : W.HSProjector) (x : X.HSProjector)

/-- Swap the first two factors of a right-associated triple product. -/
def headSwap : symmetricLaws.prod V (symmetricLaws.prod W X) ≅ symmetricLaws.prod W (symmetricLaws.prod V X) :=
  (symmetricLaws.assocIso v w x).symm ≪≫
    (symmetricLaws.ketBoundaryIsos.partialComposition.tensorIso partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing
      (symmetricLaws.swapIso v w) (Iso.refl X) ≪≫ symmetricLaws.assocIso w v x)

theorem headSwap_hom :
    (symmetricLaws.headSwap v w x).hom = (symmetricLaws.assocIso v w x).inv ≫
      symmetricLaws.tensorMap (symmetricLaws.swapIso v w).hom (𝟙 X) ≫ (symmetricLaws.assocIso w v x).hom := rfl

/-- All three constituent isomorphisms are unitary. -/
theorem headSwap_unitary :
    (symmetricLaws.headSwap v w x).inv = imageDagger partitionFunction traceFolds (symmetricLaws.headSwap v
      w x).hom := by
  have ht := symmetricLaws.ketBoundaryIsos.partialComposition.tensorIso_unitary partitionFunction traceFolds
    cylinders symmetricLaws.coherent.gluing
    (symmetricLaws.swapIso v w) (Iso.refl X) (symmetricLaws.swapIso_unitary v w)
    ((imageDagger_id partitionFunction traceFolds X).symm)
  simp only [headSwap, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    imageDagger_comp, symmetricLaws.assocIso_unitary, ht, imageDagger_invol]

/-- Changing the spectator commutes with swapping the first two factors. -/
theorem headSwap_natural (y : Y.HSProjector) (f : X ⟶ Y) :
    symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.tensorMap (𝟙 W) f) ≫ (symmetricLaws.headSwap v w y).hom =
      (symmetricLaws.headSwap v w x).hom ≫ symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.tensorMap (𝟙 V) f) := by
  have hleft : symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.tensorMap (𝟙 W) f) ≫
    (symmetricLaws.assocIso v w y).inv =
      (symmetricLaws.assocIso v w x).inv ≫ symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod V W)) f := by
    apply (cancel_mono (symmetricLaws.assocIso v w y).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have he := symmetricLaws.assocIso_natural v w x v w y (𝟙 V) (𝟙 W) f
    simp only [TensorData.PartialComposition.tensorHom_id] at he
    rw [he, Iso.inv_hom_id_assoc]
  have hmiddle : symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod V W)) f ≫ symmetricLaws.tensorMap
    (symmetricLaws.swapIso v w).hom (𝟙 Y) =
      symmetricLaws.tensorMap (symmetricLaws.swapIso v w).hom (𝟙 X) ≫ symmetricLaws.tensorMap (𝟙
        (symmetricLaws.prod W V)) f := by
    simp only [tensorMap, ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp, Category.comp_id]
  have hright : symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod W V)) f ≫ (symmetricLaws.assocIso w v y).hom =
      (symmetricLaws.assocIso w v x).hom ≫ symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.tensorMap (𝟙 V) f) := by
    simpa only [TensorData.PartialComposition.tensorHom_id] using
      symmetricLaws.assocIso_natural w v x w v y (𝟙 W) (𝟙 V) f
  rw [symmetricLaws.headSwap_hom, symmetricLaws.headSwap_hom]
  rw [← Category.assoc (symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.tensorMap (𝟙 W) f))
    (symmetricLaws.assocIso v w y).inv, hleft]
  simp only [Category.assoc]
  rw [← Category.assoc (symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod V W)) f)
    (symmetricLaws.tensorMap (symmetricLaws.swapIso v w).hom (𝟙 Y)), hmiddle]
  simp only [Category.assoc]
  rw [hright]

/-- The inverse law for the geometric swap descends to the head swap. -/
theorem headSwap_invol
    (hs : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B)) :
    (symmetricLaws.headSwap v w x).hom ≫ (symmetricLaws.headSwap w v x).hom =
      𝟙 (symmetricLaws.prod V (symmetricLaws.prod W X)) := by
  have ht : symmetricLaws.tensorMap (symmetricLaws.swapIso v w).hom (𝟙 X) ≫
      symmetricLaws.tensorMap (symmetricLaws.swapIso w v).hom (𝟙 X) = 𝟙 (symmetricLaws.prod
        (symmetricLaws.prod V W) X) := by
    change symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing _ _ ≫
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing _ _ = _
    rw [← TensorData.PartialComposition.tensorHom_comp, symmetricLaws.swapIso_comp hs v w,
      Category.id_comp, TensorData.PartialComposition.tensorHom_id]
  rw [symmetricLaws.headSwap_hom, symmetricLaws.headSwap_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (symmetricLaws.tensorMap (symmetricLaws.swapIso v w).hom (𝟙 X))
    (symmetricLaws.tensorMap (symmetricLaws.swapIso w v).hom (𝟙 X)), ht, Category.id_comp, Iso.inv_hom_id]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
