module

public import Wormholes.SpatialOutwardTensor

/-!
# Reassociation and the exchange of the middle summands

The two ways of separating three outgoing and three incoming families
carry each component to the same target by the same isomorphism. The
argument allows nontrivial automorphisms of a component.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Boundary (paired assoc)

universe w u v
variable {Component : Type u} [Groupoid.{v} Component]

private theorem pass_assoc (D : Boundary.{w} Component) (i : D.Index) (P : Component) (f : P ≅ D.piece i) :
    (⟨i, P, f ≪≫ Iso.refl _⟩ : D.ComponentIso) = ⟨i, P, Iso.refl _ ≪≫ f⟩ := by simp

theorem assoc_paired {A B X A' B' X' : Boundary.{w} Component} (u : A ⟶ A') (v : B ⟶ B') (k : X ⟶ X') :
    paired (paired u v) k ≫ assoc A' B' X' =
      (assoc A B X : _ ⟶ _) ≫ paired u (paired v k) := by
  apply Boundary.determined_by_origins
  intro i
  rw [Boundary.carry_origin, Boundary.carry_origin]
  rcases i with ((i | i) | i)
  · exact pass_assoc (A'.sum (B'.sum X')) (.inl (u.indexEquiv i)) _ (u.onPiece i)
  · exact pass_assoc (A'.sum (B'.sum X')) (.inr (.inl (v.indexEquiv i))) _ (v.onPiece i)
  · exact pass_assoc (A'.sum (B'.sum X')) (.inr (.inr (k.indexEquiv i))) _ (k.onPiece i)

private def five (P : Component) : P ≅ P :=
  (((Iso.refl P ≪≫ Iso.refl P) ≪≫ Iso.refl P) ≪≫ Iso.refl P) ≪≫ Iso.refl P

private theorem first (D : Boundary.{w} Component) (i : D.Index) :
    (⟨i, D.piece i, five _ ≪≫ (five _ ≪≫ Iso.refl _)⟩ : D.ComponentIso) =
      ⟨i, D.piece i, Iso.refl _ ≪≫ (Iso.refl _ ≪≫ five _)⟩ := by simp [five]

private theorem middle (D : Boundary.{w} Component) (i : D.Index) :
    (⟨i, D.piece i, five _ ≪≫ (five _ ≪≫ Iso.refl _)⟩ : D.ComponentIso) =
      ⟨i, D.piece i, Iso.refl _ ≪≫ (five _ ≪≫ five _)⟩ := by simp [five]

private theorem last (D : Boundary.{w} Component) (i : D.Index) :
    (⟨i, D.piece i, Iso.refl _ ≪≫ (five _ ≪≫ Iso.refl _)⟩ : D.ComponentIso) =
      ⟨i, D.piece i, Iso.refl _ ≪≫ (five _ ≪≫ five _)⟩ := by simp [five]

theorem swapMiddle_assoc (A B X Y U V : Boundary.{w} Component) :
    paired (swapMiddle A B X Y) (𝟙 (U.sum V)) ≫
      swapMiddle (A.sum X) (B.sum Y) U V ≫ paired (assoc A X U) (assoc B Y V) =
    (assoc (A.sum B) (X.sum Y) (U.sum V) : _ ⟶ _) ≫
      paired (𝟙 (A.sum B)) (swapMiddle X Y U V) ≫ swapMiddle A B (X.sum U) (Y.sum V) := by
  apply Boundary.determined_by_origins
  intro i
  rw [Boundary.carry_origin, Boundary.carry_origin]
  let D := (A.sum (X.sum U)).sum (B.sum (Y.sum V))
  rcases i with (((i | i) | (i | i)) | (i | i))
  · exact first D (.inl (.inl i))
  · exact first D (.inr (.inl i))
  · exact middle D (.inl (.inr (.inl i)))
  · exact middle D (.inr (.inr (.inl i)))
  · exact last D (.inl (.inr (.inr i)))
  · exact last D (.inr (.inr (.inr i)))

end Wormholes.Spatial.Germ.Outward
