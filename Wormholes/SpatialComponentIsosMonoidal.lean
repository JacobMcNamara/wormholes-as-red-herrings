module

public import Wormholes.SpatialComponentIsoGroupoid
public import Wormholes.SpatialStructural

/-!
# The unit isomorphisms, associator and symmetry on components

These maps preserve each component and its isomorphism X ≅ Aᵢ,
acting only on the index in the finite disjoint union.
-/

public section

namespace Wormholes.Spatial.Boundary

open CategoryTheory

universe w u v

theorem emptyComponentIso (C : Type u) [Category.{v} C] : IsEmpty (ComponentIso (empty.{w} C)) :=
  ⟨fun x => PEmpty.elim x.1⟩

variable {C : Type u} [Category.{v} C]

private theorem retain (A : Boundary.{w} C) (i : A.Index) (X : C) (p : X ≅ A.piece i) :
    (⟨i, X, p ≪≫ Iso.refl _⟩ : A.ComponentIso) = ⟨i, X, p⟩ := by simp

theorem carry_unitL (A : Boundary.{w} C) (x : A.ComponentIso) :
    carry (unitL A) x = (split (empty C) A).symm (Sum.inr x) := by
  rcases x with ⟨i, X, p⟩
  exact retain ((empty C).sum A) (.inr i) X p

theorem carry_unitR (A : Boundary.{w} C) (x : A.ComponentIso) :
    carry (unitR A) x = (split A (empty C)).symm (Sum.inl x) := by
  rcases x with ⟨i, X, p⟩
  exact retain (A.sum (empty C)) (.inl i) X p

theorem carry_assoc (A B D : Boundary.{w} C) (z : (A.ComponentIso ⊕ B.ComponentIso) ⊕ D.ComponentIso) :
    carry (assoc A B D) ((split (A.sum B) D).symm (Sum.map (split A B).symm id z)) =
      (split A (B.sum D)).symm (Sum.map id (split B D).symm ((Equiv.sumAssoc _ _ _) z)) := by
  rcases z with ((⟨i, X, p⟩ | ⟨i, X, p⟩) | ⟨i, X, p⟩)
  · exact retain (A.sum (B.sum D)) (.inl i) X p
  · exact retain (A.sum (B.sum D)) (.inr (.inl i)) X p
  · exact retain (A.sum (B.sum D)) (.inr (.inr i)) X p

theorem carry_reassoc (A B D : Boundary.{w} C) (z : A.ComponentIso ⊕ (B.ComponentIso ⊕ D.ComponentIso)) :
    carry (reassoc A B D) ((split A (B.sum D)).symm (Sum.map id (split B D).symm z)) =
      (split (A.sum B) D).symm (Sum.map (split A B).symm id ((Equiv.sumAssoc _ _ _).symm z)) := by
  rcases z with (⟨i, X, p⟩ | (⟨i, X, p⟩ | ⟨i, X, p⟩))
  · exact retain ((A.sum B).sum D) (.inl (.inl i)) X p
  · exact retain ((A.sum B).sum D) (.inl (.inr i)) X p
  · exact retain ((A.sum B).sum D) (.inr i) X p

theorem carry_swap (A B : Boundary.{w} C) (z : A.ComponentIso ⊕ B.ComponentIso) :
    carry (swap A B) ((split A B).symm z) = (split B A).symm z.swap := by
  rcases z with (⟨i, X, p⟩ | ⟨i, X, p⟩)
  · exact retain (B.sum A) (.inr i) X p
  · exact retain (B.sum A) (.inl i) X p

end Wormholes.Spatial.Boundary
