module

public import Wormholes.BordismGluingDiagrams

/-!
# Testing a boundary component using maps from K

For a component B take maps K ⟶ B and maps K ⟶ B^∨. Use their
disjoint union so both choices of arrow of time are distinguished
even when B ≅ B^∨. This also detects internal automorphisms.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace BoundaryTest

variable (hermitianData) (K : Component)
local notation "η" => fun P => Functor.congr_obj hermitianData.reverseArrowOfTime_sq P

/-- The two summands distinguish the two directions even for self-dual labels. -/
abbrev Signed (P : Component) := ULift.{u} ((K ⟶ P) ⊕ (K ⟶ hermitianData.reverseArrowOfTime.obj P))

def signedFunctor : Component ⥤ Type (max u v) where
  obj := Signed hermitianData K
  map f := ↾fun z => ⟨Sum.map (· ≫ f) (· ≫ hermitianData.reverseArrowOfTime.map f) z.down⟩
  map_id P := by
    ext z : 3
    rcases z with ⟨a | a⟩
    · exact congrArg (fun f => ULift.up (Sum.inl f)) (Category.comp_id a)
    · change ULift.up (Sum.inr (a ≫ hermitianData.reverseArrowOfTime.map (𝟙 P))) = ULift.up (Sum.inr a)
      rw [hermitianData.reverseArrowOfTime.map_id, Category.comp_id]
  map_comp f g := by
    ext z : 3
    rcases z with ⟨a | a⟩
    · exact congrArg (fun f => ULift.up (Sum.inl f)) (Category.assoc a f g).symm
    · change ULift.up (Sum.inr (a ≫ hermitianData.reverseArrowOfTime.map (f ≫ g))) =
        ULift.up (Sum.inr ((a ≫ hermitianData.reverseArrowOfTime.map f) ≫ hermitianData.reverseArrowOfTime.map
          g))
      rw [hermitianData.reverseArrowOfTime.map_comp, Category.assoc]

def underlyingIsoAt (P : Component) : (signedFunctor hermitianData K).obj (hermitianData.reverseArrowOfTime.obj
    P) ≅ (signedFunctor hermitianData K).obj P where
  hom := ↾fun z => ⟨Sum.elim Sum.inr (fun f => Sum.inl (f ≫ eqToHom (η P))) z.down⟩
  inv := ↾fun z => ⟨Sum.elim (fun f => Sum.inr (f ≫ eqToHom (η P).symm)) Sum.inl z.down⟩
  hom_inv_id := by
    ext z : 3
    rcases z with ⟨a | a⟩
    · rfl
    · change ULift.up (Sum.inr ((a ≫ eqToHom (η P)) ≫ eqToHom (η P).symm)) = ULift.up (Sum.inr a)
      rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  inv_hom_id := by
    ext z : 3
    rcases z with ⟨a | a⟩
    · change ULift.up (Sum.inl ((a ≫ eqToHom (η P).symm) ≫ eqToHom (η P))) = ULift.up (Sum.inl a)
      rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · rfl

theorem underlyingIsoAt_natural {P Q : Component} (f : P ⟶ Q) :
    (signedFunctor hermitianData K).map (hermitianData.reverseArrowOfTime.map f) ≫
      (underlyingIsoAt hermitianData K Q).hom =
      (underlyingIsoAt hermitianData K P).hom ≫ (signedFunctor hermitianData K).map f := by
  ext z : 3
  rcases z with ⟨a | a⟩
  · rfl
  · change ULift.up (Sum.inl ((a ≫ hermitianData.reverseArrowOfTime.map (hermitianData.reverseArrowOfTime.map
      f)) ≫ eqToHom (η Q))) =
      ULift.up (Sum.inl ((a ≫ eqToHom (η P)) ≫ f))
    have h : hermitianData.reverseArrowOfTime.map (hermitianData.reverseArrowOfTime.map f) = eqToHom (η P) ≫
      f ≫ eqToHom (η Q).symm :=
      Functor.congr_hom hermitianData.reverseArrowOfTime_sq f
    rw [h]
    simp

def signedInterface : ForgetArrowOfTime hermitianData (signedFunctor hermitianData K) where
  underlyingIso := NatIso.ofComponents (underlyingIsoAt hermitianData K) (fun f =>
    underlyingIsoAt_natural hermitianData K f)
  twice P := by
    ext z : 3
    rcases z with ⟨a | a⟩
    · rfl
    · change ULift.up (Sum.inr (a ≫ eqToHom (η (hermitianData.reverseArrowOfTime.obj P)))) =
        ULift.up (Sum.inr (a ≫ hermitianData.reverseArrowOfTime.map (eqToHom (η P))))
      rw [eqToHom_map]

/-- Boolean tests on signed flags suffice to distinguish the gluing diagrams. -/
def signed : BoundaryTest hermitianData where
  componentFunctor := signedFunctor hermitianData K
  forgetArrowOfTime := signedInterface hermitianData K
  target := ULift.{max u v} Bool

end BoundaryTest

end Wormholes.Spatial.Germ.Outward
