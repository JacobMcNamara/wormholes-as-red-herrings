module

public import Wormholes.SpatialOutwardTensor
public import Wormholes.SpatialOutwardBarDual

/-!
# Reversing the arrows of time on a disjoint union

Interchanging the incoming and outgoing components of each bordism
and taking their duals commutes with disjoint union.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Boundary (paired swap map_sum pair_eqToHom)

universe w u v r z

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type r} [Groupoid.{z} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {A B X Y : Boundary.{w} Component}

private def middlePiece (P : Component) : P ≅ P :=
  (((Iso.refl P ≪≫ Iso.refl P) ≪≫ Iso.refl P) ≪≫ Iso.refl P) ≪≫ Iso.refl P

private theorem flipPiece (E : Boundary.{w} Component) (k : E.Index) :
    (⟨k, E.piece k, middlePiece _ ≪≫ Iso.refl _⟩ : E.ComponentIso) =
      ⟨k, E.piece k, Iso.refl _ ≪≫ middlePiece _⟩ := by
  simp

theorem swapMiddle_flip (A B X Y : Boundary.{w} Component) :
    swapMiddle A B X Y ≫ swap (A.sum X) (B.sum Y) =
      paired (swap A B) (swap X Y) ≫ swapMiddle B A Y X := by
  apply Boundary.determined_by_origins
  intro k
  rw [Boundary.carry_origin, Boundary.carry_origin]
  rcases k with ((k | k) | (k | k))
  · exact flipPiece ((B.sum Y).sum (A.sum X)) (.inr (.inl k))
  · exact flipPiece ((B.sum Y).sum (A.sum X)) (.inl (.inl k))
  · exact flipPiece ((B.sum Y).sum (A.sum X)) (.inr (.inr k))
  · exact flipPiece ((B.sum Y).sum (A.sum X)) (.inl (.inr k))

variable (hermitianData : Boundary.HermitianData Component)

private theorem reverse_before (A B X Y : Boundary.{w} Component) :
    paired (reverseMap hermitianData A B) (reverseMap hermitianData X Y) ≫
        swapMiddle (hermitianData.dual A) (hermitianData.dual (hermitianData.dual B)) (hermitianData.dual X)
          (hermitianData.dual (hermitianData.dual Y)) =
      paired (swap B (hermitianData.dual A)) (swap Y (hermitianData.dual X)) ≫
        swapMiddle (hermitianData.dual A) B (hermitianData.dual X) Y ≫
        paired (paired (𝟙 (hermitianData.dual A)) (𝟙 (hermitianData.dual X))) (paired (hermitianData.eta B)
          (hermitianData.eta Y)) := by
  rw [reverseMap, reverseMap, paired, ← Boundary.pair_trans, Category.assoc]
  exact congrArg (fun f => paired (swap B (hermitianData.dual A)) (swap Y (hermitianData.dual X)) ≫ f)
    (swapMiddle_natural (𝟙 (hermitianData.dual A)) (hermitianData.eta B) (𝟙 (hermitianData.dual X))
      (hermitianData.eta Y))

private theorem reverse_after (A B X Y : Boundary.{w} Component) :
    paired (eqToHom (map_sum hermitianData.reverseArrowOfTime A X).symm) (𝟙 (B.sum Y)) ≫
        eqToHom (congrArg (Boundary.sum (hermitianData.dual (A.sum X))) (hermitianData.dual_sq (B.sum Y)).symm) =
      paired (paired (𝟙 (hermitianData.dual A)) (𝟙 (hermitianData.dual X))) (paired (hermitianData.eta B)
        (hermitianData.eta Y)) ≫
        paired (𝟙 ((hermitianData.dual A).sum (hermitianData.dual X)))
          (eqToHom (map_sum hermitianData.reverseArrowOfTime (hermitianData.dual B)
            (hermitianData.dual Y)).symm) ≫
        paired (eqToHom (map_sum hermitianData.reverseArrowOfTime A X).symm)
          (hermitianData.inverseDualIso (eqToHom (map_sum hermitianData.reverseArrowOfTime B Y).symm)) := by
  have hid (P : Boundary.{w} Component) : 𝟙 P = eqToHom (rfl : P = P) := rfl
  unfold paired Boundary.HermitianData.eta Boundary.HermitianData.inverseDualIso
  simp only [hid, pair_eqToHom]
  erw [eqToHom_map, pair_eqToHom, pair_eqToHom, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  rfl

theorem reverse_shuffle (A B X Y : Boundary.{w} Component) :
    shuffle hermitianData A B X Y ≫ reverseMap hermitianData (A.sum X) (B.sum Y) =
      paired (reverseMap hermitianData A B) (reverseMap hermitianData X Y) ≫
        shuffle hermitianData (hermitianData.dual B) (hermitianData.dual A) (hermitianData.dual Y)
          (hermitianData.dual X) ≫
        paired (eqToHom (map_sum hermitianData.reverseArrowOfTime A X).symm)
          (hermitianData.inverseDualIso (eqToHom (map_sum hermitianData.reverseArrowOfTime B Y).symm)) := by
  rw [shuffle, shuffle, reverseMap_transport hermitianData (A.sum X) (B.sum Y), Category.assoc,
    ← Category.assoc (paired _ _) (swap _ _), Boundary.swap_trans, Category.assoc,
    ← Category.assoc (swapMiddle _ _ _ _), swapMiddle_flip]
  rw [Category.assoc, Category.assoc, ← Category.assoc (paired (reverseMap _ _ _) _),
    reverse_before]
  simp only [Category.assoc]
  erw [reverse_after hermitianData A B X Y]
  rfl

theorem reverse_tensor (unionData : Union boundaryFunctor) (x : BordismIsoClass boundaryFunctor hermitianData
    A B) (y : BordismIsoClass boundaryFunctor hermitianData X Y) :
    reverse hermitianData (A.sum X) (B.sum Y) (unionData.tensor hermitianData x y) =
      change hermitianData (eqToHom (map_sum hermitianData.reverseArrowOfTime B Y).symm)
        (eqToHom (map_sum hermitianData.reverseArrowOfTime A X).symm)
        (unionData.tensor hermitianData (reverse hermitianData A B x) (reverse hermitianData X Y y)) := by
  unfold reverse Union.tensor change
  erw [unionData.pair_relabelBoundary]
  simp only [relabelBoundary_comp, Category.assoc]
  exact congrArg (fun k => relabelBoundary k (unionData.pair x y)) (reverse_shuffle hermitianData A B X Y)

theorem reverse_tensor_heq (unionData : Union boundaryFunctor) (x : BordismIsoClass boundaryFunctor
    hermitianData A B) (y : BordismIsoClass boundaryFunctor hermitianData X Y) :
    HEq (unionData.tensor hermitianData (reverse hermitianData A B x) (reverse hermitianData X Y y))
      (reverse hermitianData (A.sum X) (B.sum Y) (unionData.tensor hermitianData x y)) := by
  rw [reverse_tensor hermitianData unionData]
  exact (change_heq hermitianData _ _ _).symm

end Wormholes.Spatial.Germ.Outward
