module

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

/-!
# Strict natural transformations as strong transformations

A strict functor into a strict bicategory defines a pseudofunctor on
the locally discrete source. Its natural transformations give strong
transformations with equality comparisons. Applying the Grothendieck
construction to the resulting maps of presheaves is strictly functorial.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Split

set_option backward.isDefEq.respectTransparency false

variable {I B : Type*} [Category* I] [Bicategory B] [Strict B] {F middleFunctor H : I ⥤ B}

attribute [local simp]
  Strict.leftUnitor_eqToIso Strict.rightUnitor_eqToIso Strict.associator_eqToIso

/-- The naturality squares are converted to naturality 2-isomorphisms. -/
def strong (a : F ⟶ middleFunctor) : F.toPseudofunctor' ⟶ middleFunctor.toPseudofunctor' where
  app x := a.app x.as
  naturality f := eqToIso (a.naturality f.as)
  naturality_naturality {x y f g} e := by
    obtain rfl := LocallyDiscrete.eq_of_hom e
    have : e = 𝟙 _ := Subsingleton.elim _ _
    rw [this]
    simp
  naturality_id x := by simp
  naturality_comp f g := by simp

private theorem eq_strong {a b : F.toPseudofunctor' ⟶ middleFunctor.toPseudofunctor'}
    (h : a.app = b.app) (k : HEq (@a.naturality) (@b.naturality)) : a = b := by
  cases a
  cases b
  cases h
  cases k
  rfl

theorem strong_id (F : I ⥤ B) : strong (𝟙 F) = 𝟙 F.toPseudofunctor' := by
  apply eq_strong
  · rfl
  apply heq_of_eq
  funext _ _ f
  apply Iso.ext
  simp [strong]

theorem strong_comp (a : F ⟶ middleFunctor) (b : middleFunctor ⟶ H) :
    strong (a ≫ b) = strong a ≫ strong b := by
  apply eq_strong
  · rfl
  apply heq_of_eq
  funext _ _ f
  apply Iso.ext
  simp [strong]

section

universe u v u' v'
variable {C : Type u} [Category.{v} C] {P Q R : Cᵒᵖ ⥤ Cat.{v',u'}}

/-- The induced functor over the base, including the 𝓧-preserving local diffeomorphisms. -/
abbrev totalMap (a : P ⟶ Q) :=
  Pseudofunctor.CoGrothendieck.map (strong a)

theorem totalMap_id (P : Cᵒᵖ ⥤ Cat.{v',u'}) : totalMap (𝟙 P) = 𝟭 _ := by
  unfold totalMap
  rw [strong_id, Pseudofunctor.CoGrothendieck.map_id_eq]

theorem totalMap_comp (a : P ⟶ Q) (b : Q ⟶ R) :
    totalMap (a ≫ b) = totalMap a ⋙ totalMap b := by
  unfold totalMap
  rw [strong_comp, Pseudofunctor.CoGrothendieck.map_comp_eq]

end

end Split

end Wormholes.Source
