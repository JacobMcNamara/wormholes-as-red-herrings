module

public import Wormholes.HeadCoherence
public import Wormholes.AssociativityUnits

/-!
# Head swaps from the ordinary hexagon

The left unit law follows by inserting the empty object into a hexagon
and cancelling the common swap. The pentagon moves a trailing spectator
through the hexagon to give the splitting law for head swaps.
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

/-- The hexagon exchanging a product with a third object. -/
def SwapHexagon : Prop :=
  ∀ {V W K : ProjectorImage bordisms partitionFunction traceFolds} (v : V.HSProjector) (w : W.HSProjector)
    (k : K.HSProjector),
    (symmetricLaws.swapIso (symmetricLaws.prodHSProjector v w) k).hom =
      (symmetricLaws.assocIso v w k).hom ≫
        symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.swapIso w k).hom ≫
          (symmetricLaws.assocIso v k w).inv ≫
            symmetricLaws.tensorMap (symmetricLaws.swapIso v k).hom (𝟙 W) ≫ (symmetricLaws.assocIso k v w).hom

variable {V W K X : ProjectorImage bordisms partitionFunction traceFolds}
  (v : V.HSProjector) (w : W.HSProjector) (k : K.HSProjector) (x : X.HSProjector)

/-- The left triangle and hexagon force the exchange with the empty object. -/
theorem headSwap_empty_of_hexagon (unitorLaws : boundaryOps.UnitorLaws) (tri : boundaryOps.Triangles)
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds)) :
    (symmetricLaws.headSwap (ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial) v x).hom =
      (symmetricLaws.unitLIso (symmetricLaws.prodHSProjector v x) unitorLaws).inv ≫ symmetricLaws.tensorMap
        (𝟙 V) (symmetricLaws.unitLIso x unitorLaws).hom := by
  apply (cancel_epi (symmetricLaws.unitLIso (symmetricLaws.prodHSProjector v x) unitorLaws).hom).mp
  rw [Iso.hom_inv_id_assoc]
  apply (cancel_epi (symmetricLaws.swapIso x v).hom).mp
  have he := symmetricLaws.swapIso_natural x v
    (symmetricLaws.prodHSProjector (ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial) x) v
      (symmetricLaws.unitLIso x unitorLaws).hom (𝟙 V)
  rw [hh, ← Category.assoc, symmetricLaws.triangle_left unitorLaws tri.left,
    ← Category.assoc, ← symmetricLaws.unitLIso_natural unitorLaws (symmetricLaws.prodHSProjector x v)
      (symmetricLaws.prodHSProjector v x) (symmetricLaws.swapIso x v).hom, Category.assoc] at he
  exact he

@[reassoc]
private theorem assocPentagon_cross (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)) :
    symmetricLaws.tensorMap (symmetricLaws.assocIso v w k).inv (𝟙 X) ≫
      (symmetricLaws.assocIso (symmetricLaws.prodHSProjector v w) k x).hom =
      (symmetricLaws.assocIso v (symmetricLaws.prodHSProjector w k) x).hom ≫
        symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.assocIso w k x).hom ≫
          (symmetricLaws.assocIso v w (symmetricLaws.prodHSProjector k x)).inv := by
  apply (cancel_epi (symmetricLaws.assocIso v (symmetricLaws.prodHSProjector w k) x).inv).mp
  rw [symmetricLaws.assocPentagon_left_assoc v w k x hp]
  simp only [Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]

private theorem tensor_comp_right {A B C E : ProjectorImage bordisms partitionFunction traceFolds}
    (f : A ⟶ B) (g : B ⟶ C) :
    symmetricLaws.tensorMap (f ≫ g) (𝟙 E) = symmetricLaws.tensorMap f (𝟙 E) ≫ symmetricLaws.tensorMap g
      (𝟙 E) := by
  simpa only [Category.id_comp] using symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp
    partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing f (𝟙 E) g (𝟙 E)

private theorem tensor_comp_left {A B C E : ProjectorImage bordisms partitionFunction traceFolds}
    (f : A ⟶ B) (g : B ⟶ C) :
    symmetricLaws.tensorMap (𝟙 E) (f ≫ g) = symmetricLaws.tensorMap (𝟙 E) f ≫ symmetricLaws.tensorMap
      (𝟙 E) g := by
  simpa only [Category.id_comp] using symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp
    partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing (𝟙 E) f (𝟙 E) g

set_option maxHeartbeats 650000 in
/-- The hexagon with an arbitrary trailing spectator, expressed by head swaps. -/
theorem headSwap_split_of_hexagon (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction)
    (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds)) :
    (symmetricLaws.headSwap (symmetricLaws.prodHSProjector v w) k x).hom =
      (symmetricLaws.assocIso v w (symmetricLaws.prodHSProjector k x)).hom ≫
        symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.headSwap w k x).hom ≫
          (symmetricLaws.headSwap v k (symmetricLaws.prodHSProjector w x)).hom ≫
            symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.assocIso v w x).inv := by
  have h₁ := symmetricLaws.assocIso_natural (symmetricLaws.prodHSProjector v k) w x
    (symmetricLaws.prodHSProjector k v) w x
    (symmetricLaws.swapIso v k).hom (𝟙 W) (𝟙 X)
  rw [TensorData.PartialComposition.tensorHom_id] at h₁
  have h₂ := symmetricLaws.assocIso_natural v (symmetricLaws.prodHSProjector w k) x v
    (symmetricLaws.prodHSProjector k w) x
    (𝟙 V) (symmetricLaws.swapIso w k).hom (𝟙 X)
  simp only [symmetricLaws.headSwap_hom, hh v w k, symmetricLaws.tensor_comp_right,
    symmetricLaws.tensor_comp_left, Category.assoc]
  rw [symmetricLaws.assocPentagon_right k v w x hp]
  rw [← Category.assoc (symmetricLaws.tensorMap (symmetricLaws.tensorMap (symmetricLaws.swapIso v k).hom (𝟙 W))
    (𝟙 X)),
    h₁, Category.assoc (symmetricLaws.assocIso (symmetricLaws.prodHSProjector v k) w x).hom,
    symmetricLaws.assocPentagon_cross_assoc v k w x hp]
  rw [← Category.assoc (symmetricLaws.tensorMap (symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.swapIso w k).hom)
    (𝟙 X)),
    h₂, Category.assoc (symmetricLaws.assocIso v (symmetricLaws.prodHSProjector w k) x).hom,
    symmetricLaws.assocPentagon_right_assoc v w k x hp]
  simp only [Iso.inv_hom_id_assoc]

/-- The ordinary geometric triangle, pentagon and hexagon suffice for head coherence. -/
theorem headCoherence_of_hexagon (unitorLaws : boundaryOps.UnitorLaws) (tri : boundaryOps.Triangles)
    (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
      (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds)) :
    symmetricLaws.HeadCoherence (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds) unitorLaws where
  unit v x := symmetricLaws.headSwap_empty_of_hexagon v x unitorLaws tri hh
  split v w k x := symmetricLaws.headSwap_split_of_hexagon v w k x hp hh

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
