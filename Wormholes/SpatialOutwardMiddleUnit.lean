module

public import Wormholes.SpatialOutwardUnit

/-!
# Moving empty summands through the middle exchange

Both placements of the empty pair retain each presentation of every
nonempty component and send it to the same summand.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Boundary (paired pair unitL split carry comp ident carry_comp carry_pair
  carry_unitL carry_ident)

universe w u v

variable {Component : Type u} [Groupoid.{v} Component]

local notation "emptyBoundary" => Boundary.empty Component

theorem unitL_natural {A B : Boundary.{w} Component} (u : A ⟶ B) :
    (show A ⟶ (emptyBoundary).sum A from unitL A) ≫ paired (𝟙 emptyBoundary) u = u ≫ unitL B := by
  apply Boundary.carry_injective
  ext x : 1
  change carry (comp (pair (ident emptyBoundary) u) (unitL A)) x = carry (comp (unitL B) u) x
  rw [carry_comp, carry_comp, carry_unitL, carry_unitL, carry_pair, Sum.map_inr]

private theorem retainMiddle (U : Boundary.{w} Component) (k : U.Index) (P : Component) (f : P ≅ U.piece k) :
    (⟨k, P, f ≪≫ ((((Iso.refl _ ≪≫ Iso.refl _) ≪≫ Iso.refl _) ≪≫ Iso.refl _) ≪≫ Iso.refl _)⟩ :
      U.ComponentIso) = ⟨k, P, f⟩ := by simp

theorem middle_unit (A B : Boundary.{w} Component) :
    paired (unitL A) (unitL B) ≫ swapMiddle emptyBoundary A emptyBoundary B =
      (show A.sum B ⟶ (emptyBoundary).sum (A.sum B) from unitL (A.sum B)) ≫
        paired (unitL emptyBoundary) (𝟙 (A.sum B)) := by
  apply Boundary.carry_injective
  ext x : 1
  obtain ⟨x,rfl⟩ := (split A B).symm.surjective x
  change carry (comp (swapMiddle emptyBoundary A emptyBoundary B) (pair (unitL A) (unitL B))) _ =
    carry (comp (pair (unitL emptyBoundary) (ident (A.sum B))) (unitL (A.sum B))) _
  rw [carry_comp, carry_comp, carry_pair, carry_unitL, carry_pair, Sum.map_inr, carry_ident]
  rcases x with ⟨k,P,f⟩ | ⟨k,P,f⟩
  · rw [Sum.map_inl, carry_unitL]
    exact retainMiddle (((emptyBoundary).sum emptyBoundary).sum (A.sum B)) (.inr (.inl k)) P f
  · rw [Sum.map_inr, carry_unitL]
    exact retainMiddle (((emptyBoundary).sum emptyBoundary).sum (A.sum B)) (.inr (.inr k)) P f

end Wormholes.Spatial.Germ.Outward
