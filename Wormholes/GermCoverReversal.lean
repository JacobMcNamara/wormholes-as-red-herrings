module

public import Wormholes.GermOrientedCoverWithNormal
public import Mathlib.CategoryTheory.EqToHom

/-!
# Conjugation and reversal of the arrow of time on an oriented cover

Conjugation replaces the orientation by its opposite, keeping the
normal fixed. Reversing the arrow of time negates the normal and
keeps the orientation fixed. Both operations leave the underlying
cover unchanged. The latter acts on isomorphisms by (f^∨)⁻¹.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.OrientedCoverWithNormal

open Filter
open scoped Topology

universe u v
open CategoryTheory

variable {V : Type*} {X Y : OrientedCoverWithNormal.{u,v} V}

def conjugate (X : OrientedCoverWithNormal.{u,v} V) : OrientedCoverWithNormal.{u,v} V where
  cover := X.cover
  oriented := X.orientedᶜ
  normal := X.normal
  deck_orientation x := not_congr (X.deck_orientation x)
  deck_normal := X.deck_normal

theorem conjugate_twice (X : OrientedCoverWithNormal.{u,v} V) : X.conjugate.conjugate = X := by
  cases X
  unfold conjugate
  congr 1
  exact compl_compl _

def bar (V : Type*) : OrientedCoverWithNormal.{u,v} V ⥤ OrientedCoverWithNormal.{u,v} V where
  obj := conjugate
  map f := ⟨f.germ, fun x => not_congr (f.orientation x), f.normal⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem bar_involutive (V : Type*) : bar.{u,v} V ⋙ bar V = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (F := bar V ⋙ bar V) (G := 𝟭 _) (fun X => X.conjugate_twice) ?_
  intro X Y f
  apply (toCover V).map_injective
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  change f.germ = (𝟙 X.cover) ≫ f.germ ≫ (𝟙 Y.cover)
  rw [Category.id_comp, Category.comp_id]

theorem bar_interchange (X : OrientedCoverWithNormal.{u,v} V) :
    (bar V).map X.interchange = X.conjugate.interchange := rfl

variable [AddCommGroup V]

def reversed (X : OrientedCoverWithNormal.{u,v} V) : OrientedCoverWithNormal.{u,v} V where
  cover := X.cover
  oriented := X.oriented
  normal x := -X.normal x
  deck_orientation := X.deck_orientation
  deck_normal x := congrArg Neg.neg (X.deck_normal x)

theorem reversed_twice (X : OrientedCoverWithNormal.{u,v} V) : X.reversed.reversed = X := by
  simp [reversed]

def reverseArrowOfTime (V : Type*) [AddCommGroup V] : OrientedCoverWithNormal.{u,v} V ⥤ OrientedCoverWithNormal.{u,v} V where
  obj := reversed
  map f := ⟨f.germ, f.orientation, fun x => congrArg Neg.neg (f.normal x)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem reverseArrowOfTime_involutive (V : Type*) [AddCommGroup V] :
    reverseArrowOfTime.{u,v} V ⋙ reverseArrowOfTime V = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (F := reverseArrowOfTime V ⋙ reverseArrowOfTime V) (G := 𝟭 _) (fun X => X.reversed_twice) ?_
  intro X Y f
  apply (toCover V).map_injective
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  change f.germ = (𝟙 X.cover) ≫ f.germ ≫ (𝟙 Y.cover)
  rw [Category.id_comp, Category.comp_id]

theorem reverseArrowOfTime_interchange (X : OrientedCoverWithNormal.{u,v} V) :
    (reverseArrowOfTime V).map X.interchange = X.reversed.interchange := rfl

theorem bar_reverseArrowOfTime (V : Type*) [AddCommGroup V] :
    bar.{u,v} V ⋙ reverseArrowOfTime V = reverseArrowOfTime V ⋙ bar V := rfl

theorem bar_forget (V : Type*) : bar.{u,v} V ⋙ toCover V = toCover V := rfl

theorem reverseArrowOfTime_forget (V : Type*) [AddCommGroup V] :
    reverseArrowOfTime.{u,v} V ⋙ toCover V = toCover V := rfl

end Wormholes.Spatial.Germ.OrientedCoverWithNormal
