module

public import Wormholes.SpatialOutwardTensor
public import Wormholes.SpatialPartialDuality

/-!
# The disjoint union shuffle for two empty inputs

Only the two output components have flags. The middle permutation
retains their piece isomorphisms and places them in the left summand.
Consequently either order of appending the empty entry gives the same
boundary identification.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Boundary (appendEmpty paired pair ident split carry comp carry_comp carry_pair
  carry_unitR carry_ident unitR)

universe w u v

variable {Component : Type u} [Groupoid.{v} Component]

private theorem shuffle_retain (D : Boundary.{w} Component) (k : D.Index) (X : Component) (f : X ≅ D.piece k) :
    (⟨k, X, f ≪≫ ((((Iso.refl _ ≪≫ Iso.refl _) ≪≫ Iso.refl _) ≪≫ Iso.refl _) ≪≫ Iso.refl _)⟩ :
      D.ComponentIso) = ⟨k,X,f⟩ := by simp

private theorem swapMiddle_output (A B U : Boundary.{w} Component) (z : A.ComponentIso ⊕ B.ComponentIso) :
    carry (swapMiddle A U B U)
      ((split (A.sum U) (B.sum U)).symm
        (Sum.map (fun x => (split A U).symm (.inl x)) (fun y => (split B U).symm (.inl y)) z)) =
      (split (A.sum B) (U.sum U)).symm (.inl ((split A B).symm z)) := by
  rcases z with ⟨i,X,f⟩ | ⟨j,Y,g⟩
  · exact shuffle_retain ((A.sum B).sum (U.sum U)) (.inl (.inl i)) X f
  · exact shuffle_retain ((A.sum B).sum (U.sum U)) (.inl (.inr j)) Y g

private theorem empty_shuffle_aux (A B : Boundary.{w} Component) {U W : Boundary.{w} Component}
    (h : U = Boundary.empty Component) (p : U.sum U ⟶ W) (q : U ⟶ W) :
    paired (appendEmpty h A) (appendEmpty h B) ≫ swapMiddle A U B U ≫ paired (𝟙 (A.sum B)) p =
      appendEmpty h (A.sum B) ≫ paired (𝟙 (A.sum B)) q := by
  subst U
  apply Boundary.carry_injective
  ext z : 1
  obtain ⟨z,rfl⟩ := (split A B).symm.surjective z
  change carry (comp (comp (pair (ident (A.sum B)) p)
      (swapMiddle A (Boundary.empty Component) B (Boundary.empty Component))) (pair (unitR A) (unitR B))) _ =
    carry (comp (pair (ident (A.sum B)) q) (unitR (A.sum B))) _
  rw [carry_comp, carry_comp, carry_comp, carry_pair, carry_unitR, carry_pair,
    Sum.map_inl, carry_ident]
  have he : Sum.map (carry (unitR A)) (carry (unitR B)) z =
      Sum.map (fun x => (split A (Boundary.empty Component)).symm (.inl x))
        (fun y => (split B (Boundary.empty Component)).symm (.inl y)) z := by
    cases z <;> simp only [Sum.map_inl, Sum.map_inr, carry_unitR]
  rw [he, swapMiddle_output, carry_pair, Sum.map_inl, carry_ident]

theorem empty_shuffle (hermitianData : Boundary.HermitianData Component) (A B : Boundary.{w} Component) :
    paired (appendEmpty (dual_empty hermitianData) A) (appendEmpty (dual_empty hermitianData) B) ≫
        shuffle hermitianData (Boundary.empty Component) A (Boundary.empty Component) B =
      appendEmpty (dual_empty hermitianData) (A.sum B) ≫
        paired (𝟙 (A.sum B)) (hermitianData.inverseDualIso (Boundary.unitL (Boundary.empty Component))) :=
  empty_shuffle_aux A B (dual_empty hermitianData)
    (eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime (Boundary.empty Component)
      (Boundary.empty Component)).symm)
    (hermitianData.inverseDualIso (Boundary.unitL (Boundary.empty Component)))

end Wormholes.Spatial.Germ.Outward
