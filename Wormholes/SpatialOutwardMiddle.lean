module

public import Wormholes.SpatialOutwardTensor
public import Wormholes.SpatialOutwardFunctor

/-!
# Functoriality of the middle exchange

The four blocks are compared using the disjoint-union comparison at
each of the two levels. On all four types of indices the functor maps
the intervening five identity isomorphisms to the same isomorphisms
in the corresponding target family.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Boundary (paired map_sum pair_eqToHom ComponentwiseIso)

universe w u v

variable {Component : Type u} [Groupoid.{v} Component] (F : Component ⥤ Component)

local notation "boundaryFunctor" => Boundary.map F

def splitFour (A B X Y : Boundary.{w} Component) :
    (boundaryFunctor).obj ((A.sum B).sum (X.sum Y)) ⟶
      (((boundaryFunctor).obj A).sum ((boundaryFunctor).obj B)).sum (((boundaryFunctor).obj X).sum ((boundaryFunctor).obj Y)) :=
  eqToHom (map_sum F (A.sum B) (X.sum Y)) ≫
    paired (eqToHom (map_sum F A B)) (eqToHom (map_sum F X Y))

private theorem relabel_square {A B D E : Boundary.{w} Component} (ha : A = B) (hd : D = E)
    (f : ComponentwiseIso A D) (g : ComponentwiseIso B E) (he : HEq f.indexEquiv g.indexEquiv)
    (hp : ∀ i j, HEq i j → HEq (f.onPiece i) (g.onPiece j)) :
    f ≫ eqToHom hd = eqToHom ha ≫ g := by
  subst B E
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  obtain ⟨e, a⟩ := f
  obtain ⟨e', b⟩ := g
  have h' : e = e' := eq_of_heq he
  subst e'
  exact ComponentwiseIso.ext_onPiece fun i => eq_of_heq (hp i i (HEq.refl i))

private theorem map_middle_piece (P : Component) :
    F.mapIso ((((Iso.refl P ≪≫ Iso.refl P) ≪≫ Iso.refl P) ≪≫ Iso.refl P) ≪≫ Iso.refl P) =
      (((Iso.refl (F.obj P) ≪≫ Iso.refl _) ≪≫ Iso.refl _) ≪≫ Iso.refl _) ≪≫ Iso.refl _ := by
  simp

theorem map_swapMiddle (A B X Y : Boundary.{w} Component) :
    (boundaryFunctor).map (swapMiddle A B X Y) ≫ splitFour F A X B Y =
      splitFour F A B X Y ≫ swapMiddle ((boundaryFunctor).obj A) ((boundaryFunctor).obj B) ((boundaryFunctor).obj X) ((boundaryFunctor).obj Y) := by
  unfold splitFour paired
  rw [pair_eqToHom, pair_eqToHom, eqToHom_trans, eqToHom_trans]
  refine relabel_square _ _ _ _ HEq.rfl ?_
  intro i j hij
  have h : i = j := eq_of_heq hij
  subst j
  rcases i with ((k | k) | (k | k))
  · exact heq_of_eq (map_middle_piece F (A.piece k))
  · exact heq_of_eq (map_middle_piece F (B.piece k))
  · exact heq_of_eq (map_middle_piece F (X.piece k))
  · exact heq_of_eq (map_middle_piece F (Y.piece k))

end Wormholes.Spatial.Germ.Outward
