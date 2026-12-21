module

public import Wormholes.SpatialShortCylinderContraction

/-!
# Regrouping the outputs of two local cylinder tests

On each of the six summands, reversing the two triples separately
carries the same flag as reversing the regrouped triple. The middle
summands each carry the specified twist of their own component.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.BordismGluing

open CategoryTheory
open Boundary (paired)

universe w u v
variable {Component : Type u} [Groupoid.{v} Component] (hermitianData : Boundary.HermitianData Component)

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

def triplePair (A B : Boundary.{w} Component) :
    ((A.sum (conjugateBoundary A)).sum A).sum ((B.sum (conjugateBoundary B)).sum B) ⟶
      ((A.sum B).sum (conjugateBoundary (A.sum B))).sum (A.sum B) :=
  swapMiddle (A.sum (conjugateBoundary A)) A (B.sum (conjugateBoundary B)) B ≫
    paired (ketTensorMap hermitianData A A B B) (𝟙 (A.sum B))

private def rev (A X : Boundary.{w} Component) : (A.sum X).sum A ⟶ (A.sum X).sum A :=
  Boundary.comp (Boundary.reassoc A X A)
    (Boundary.comp (Boundary.pair (Boundary.ident A)
      (Boundary.comp (Boundary.swap A X)
        (Boundary.pair (Boundary.ident A) (Boundary.twist hermitianData.twistIso X))))
      (Boundary.swap (A.sum X) A))

private def five (P : Component) : P ≅ P :=
  (((Iso.refl P ≪≫ Iso.refl P) ≪≫ Iso.refl P) ≪≫ Iso.refl P) ≪≫ Iso.refl P

private def componentAut (P : Component) (f : P ≅ P) : P ≅ P :=
  (Iso.refl P ≪≫ (f ≪≫ Iso.refl P)) ≪≫ Iso.refl P

private def back (P : Component) : P ≅ P := (Iso.refl P ≪≫ Iso.refl P) ≪≫ Iso.refl P

private theorem first (D : Boundary.{w} Component) (i : D.Index) :
    (⟨i, D.piece i, componentAut _ (Iso.refl _) ≪≫ (five _ ≪≫ Iso.refl _)⟩ : D.ComponentIso) =
      ⟨i, D.piece i, (five _ ≪≫ five _) ≪≫ componentAut _ (Iso.refl _)⟩ := by simp [componentAut, five]

private theorem middle (D : Boundary.{w} Component) (i : D.Index) (f : D.piece i ≅ D.piece i) :
    (⟨i, D.piece i, componentAut _ f ≪≫ (five _ ≪≫ five _)⟩ : D.ComponentIso) =
      ⟨i, D.piece i, (five _ ≪≫ five _) ≪≫ componentAut _ f⟩ := by simp [componentAut, five]

private theorem last (D : Boundary.{w} Component) (i : D.Index) :
    (⟨i, D.piece i, back _ ≪≫ (five _ ≪≫ five _)⟩ : D.ComponentIso) =
      ⟨i, D.piece i, (five _ ≪≫ Iso.refl _) ≪≫ back _⟩ := by simp [back, five]

private def regroup (A X B Y : Boundary.{w} Component) {Z : Boundary.{w} Component} (e : X.sum Y = Z) :
    ((A.sum X).sum A).sum ((B.sum Y).sum B) ⟶ ((A.sum B).sum Z).sum (A.sum B) :=
  swapMiddle (A.sum X) A (B.sum Y) B ≫
    paired (swapMiddle A X B Y ≫ paired (𝟙 (A.sum B)) (eqToHom e)) (𝟙 (A.sum B))

private theorem rev_regroup (A X B Y : Boundary.{w} Component) {Z : Boundary.{w} Component} (e : X.sum Y = Z) :
    paired (rev hermitianData A X) (rev hermitianData B Y) ≫ regroup A X B Y e =
      regroup A X B Y e ≫ rev hermitianData (A.sum B) Z := by
  subst Z
  have h : paired (𝟙 (A.sum B)) (𝟙 (X.sum Y)) = 𝟙 ((A.sum B).sum (X.sum Y)) :=
    Boundary.pair_id _ _
  rw [regroup, eqToHom_refl, h, Category.comp_id]
  apply Boundary.determined_by_origins
  intro i
  rw [Boundary.carry_origin, Boundary.carry_origin]
  let D := ((A.sum B).sum (X.sum Y)).sum (A.sum B)
  rcases i with (((i | i) | i) | ((i | i) | i))
  · exact first D (.inr (.inl i))
  · exact middle D (.inl (.inr (.inl i))) (hermitianData.twistIso.app _)
  · exact last D (.inl (.inl (.inl i)))
  · exact first D (.inr (.inr i))
  · exact middle D (.inl (.inr (.inr i))) (hermitianData.twistIso.app _)
  · exact last D (.inl (.inl (.inr i)))

theorem triplePair_reverse (A B : Boundary.{w} Component) :
    paired (reverseThree hermitianData A) (reverseThree hermitianData B) ≫ triplePair hermitianData A B =
      triplePair hermitianData A B ≫ reverseThree hermitianData (A.sum B) :=
  rev_regroup hermitianData A (conjugateBoundary A) B (conjugateBoundary B)
    (Boundary.map_sum hermitianData.bar A B).symm

end Wormholes.Spatial.Germ.Outward.BordismGluing
