module

public import Wormholes.SourceStack

/-!
# Cartesian morphisms for a sheaf 𝓧 of groupoids

The fiber comparison in each total arrow is invertible. Its image in
the total category is therefore Cartesian, as is its composite with
the canonical Cartesian lift. This gives unique factorizations over
prescribed base maps.
-/

@[expose] public section

namespace Wormholes.Source

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck

universe u v u' v'

variable {C : Type u} [Category.{v} C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v',u'}}
  [hG : ∀ S : C, IsGroupoid (F.obj (.mk (op S)))] {X Y Z : F.CoGrothendieck}

theorem strongly_cartesian (f : X ⟶ Y) : (forget F).IsStronglyCartesian f.base f := by
  let W := domainCartesianLift (F := F) Y.fiber f.base
  let a : X ⟶ W := (ι F X.base).map f.fiber
  let b : W ⟶ Y := cartesianLift (F := F) Y.fiber f.base
  have h : a ≫ b = f := (homOver_factor (X := X) (Y := Y) f.base f.fiber).symm
  have : IsIso f.fiber := (hG X.base).all_isIso _
  have : IsIso a := (ι F X.base).map_isIso f.fiber
  have : (forget F).IsHomLift (𝟙 X.base) a := Functor.IsHomLift.map a
  have ha : (forget F).IsStronglyCartesian (𝟙 X.base) a :=
    Functor.IsStronglyCartesian.of_isIso (forget F) (𝟙 X.base) a
  have hb : (forget F).IsStronglyCartesian f.base b :=
    isStronglyCartesian_homCartesianLift (F := F) Y.fiber f.base
  have ht : (forget F).IsStronglyCartesian (𝟙 X.base ≫ f.base) (a ≫ b) :=
    Functor.IsStronglyCartesian.comp (forget F)
  rw [Category.id_comp,h] at ht
  exact ht

theorem factor_base (f : X ⟶ Z) (g : Y ⟶ Z) (k : X.base ⟶ Y.base)
    (h : k ≫ g.base = f.base) :
    ∃! l : X ⟶ Y, l.base = k ∧ l ≫ g = f := by
  have := strongly_cartesian g
  have : (forget F).IsHomLift f.base f := Functor.IsHomLift.map f
  obtain ⟨l,⟨hl,he⟩,hu⟩ := Functor.IsStronglyCartesian.universal_property
    (forget F) g.base g k f.base h.symm f
  refine ⟨l,⟨(@IsHomLift.eq_of_isHomLift _ _ _ _ (forget F) X Y k l hl).symm,he⟩,?_⟩
  rintro m ⟨hm,e⟩
  refine hu m ⟨?_,e⟩
  rw [← hm]
  exact Functor.IsHomLift.map m

theorem mono_of_base (f : X ⟶ Y) [Mono f.base] : Mono f where
  right_cancellation {Z} g h e := by
    have hb : g.base = h.base := (cancel_mono f.base).mp (congrArg Hom.base e)
    exact (factor_base (g ≫ f) f g.base rfl).unique ⟨rfl,rfl⟩ ⟨hb.symm,e.symm⟩

end Wormholes.Source
