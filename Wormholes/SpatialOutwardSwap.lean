module

public import Wormholes.SpatialOutwardTensor
public import Wormholes.SpatialOutwardFunctor

/-!
# Symmetry of disjoint union of bordisms

The symmetry interchanges the two regions. Reordering by (3.10)
identifies its restriction with the two symmetries on the incoming
and outgoing boundaries.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Boundary (paired pair_comp swap swap_trans map_sum)

universe w u v r z

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type r} [Groupoid.{z} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {A B X Y : Boundary.{w} Component}

private theorem swap_retains (W : Boundary.{w} Component) (k : W.Index) (P : Component) (i : P ≅ W.piece k) :
    (⟨k,P,i ≪≫ Iso.refl _⟩ : W.ComponentIso) = ⟨k,P,Iso.refl _ ≪≫ i⟩ := by simp

private def middleIso (P : Component) : P ≅ P :=
  (((Iso.refl P ≪≫ Iso.refl P) ≪≫ Iso.refl P) ≪≫ Iso.refl P) ≪≫ Iso.refl P

theorem swapMiddle_swap (A B X Y : Boundary.{w} Component) :
    swapMiddle A B X Y ≫ paired (swap A X) (swap B Y) =
      swap (A.sum B) (X.sum Y) ≫ swapMiddle X Y A B := by
  apply Boundary.determined_by_origins
  intro k
  rw [Boundary.carry_origin, Boundary.carry_origin]
  rcases k with ((k | k) | (k | k))
  · exact swap_retains ((X.sum A).sum (Y.sum B)) (.inl (.inr k)) _ (middleIso _)
  · exact swap_retains ((X.sum A).sum (Y.sum B)) (.inr (.inr k)) _ (middleIso _)
  · exact swap_retains ((X.sum A).sum (Y.sum B)) (.inl (.inl k)) _ (middleIso _)
  · exact swap_retains ((X.sum A).sum (Y.sum B)) (.inr (.inl k)) _ (middleIso _)

theorem dual_swap (hermitianData : Boundary.HermitianData Component) (A X : Boundary.{w} Component) :
    eqToHom (map_sum hermitianData.reverseArrowOfTime A X).symm ≫ hermitianData.inverseDualIso (swap A X) =
      swap (hermitianData.dual A) (hermitianData.dual X) ≫ eqToHom (map_sum hermitianData.reverseArrowOfTime
        X A).symm := by
  apply (cancel_epi (eqToHom (map_sum hermitianData.reverseArrowOfTime A X))).mp
  erw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, ← Category.assoc]
  have h := Boundary.map_swap hermitianData.reverseArrowOfTime A X
  change hermitianData.inverseDualIso (swap A X) ≫ eqToHom (map_sum hermitianData.reverseArrowOfTime X A) =
    eqToHom (map_sum hermitianData.reverseArrowOfTime A X) ≫ swap (hermitianData.dual A)
      (hermitianData.dual X) at h
  erw [← h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem shuffle_swap (hermitianData : Boundary.HermitianData Component) (A B X Y : Boundary.{w} Component) :
    shuffle hermitianData A B X Y ≫ paired (swap B Y) (hermitianData.inverseDualIso (swap A X)) =
      swap (B.sum (hermitianData.dual A)) (Y.sum (hermitianData.dual X)) ≫ shuffle hermitianData X Y A B := by
  rw [shuffle, shuffle, Category.assoc, pair_comp, Category.id_comp, ← Category.assoc,
    ← swapMiddle_swap, Category.assoc (swapMiddle B (hermitianData.dual A) Y (hermitianData.dual X)),
    pair_comp, Category.comp_id]
  erw [dual_swap]
  rfl

namespace Union

variable (unionData : Union boundaryFunctor)

/-- The isomorphism of the two disjoint unions induces the boundary swap. -/
def Symmetric : Prop :=
  ∀ P Q, ∃ f : unionData.join P Q ⟶ unionData.join Q P, unionData.compare P Q ≫ boundaryFunctor.map f =
    swap (boundaryFunctor.obj P) (boundaryFunctor.obj Q) ≫ unionData.compare Q P

theorem pair_swap (h : unionData.Symmetric) (x : OutgoingIsoClass boundaryFunctor A)
    (y : OutgoingIsoClass boundaryFunctor B) :
    relabelBoundary (swap A B) (unionData.pair x y) = unionData.pair y x := by
  obtain ⟨P,i,rfl⟩ := presentation x
  obtain ⟨Q,j,rfl⟩ := presentation y
  obtain ⟨f,hf⟩ := h P Q
  rw [pair_present, pair_present, relabelBoundary_present, present_eq]
  refine ⟨f, ?_⟩
  apply (cancel_epi (show A.sum B ⟶ B.sum A from swap A B)).mp
  rw [← Category.assoc, IsIso.hom_inv_id_assoc, Category.assoc, hf, ← Category.assoc,
    swap_trans, Category.assoc]

theorem tensor_swap (hermitianData : Boundary.HermitianData Component) (h : unionData.Symmetric)
    (x : BordismIsoClass boundaryFunctor hermitianData A B) (y : BordismIsoClass boundaryFunctor hermitianData
      X Y) :
    change hermitianData (swap A X) (swap B Y) (unionData.tensor hermitianData x y) =
      unionData.tensor hermitianData y x := by
  rw [tensor, tensor, change, relabelBoundary_comp, shuffle_swap, ← relabelBoundary_comp, unionData.pair_swap h]

end Union

end Wormholes.Spatial.Germ.Outward
