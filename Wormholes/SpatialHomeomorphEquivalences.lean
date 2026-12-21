module

public import Mathlib.Topology.Category.TopCat.Basic

/-! # Equivalences for topological isomorphisms and changes of coordinates -/

@[expose] public section

namespace Wormholes.Spatial

open CategoryTheory

universe u

/-- Topological-category isomorphisms are precisely homeomorphisms. -/
def isoHomeoEquiv (X Y : TopCat.{u}) : (X ≅ Y) ≃ (X ≃ₜ Y) where
  toFun := TopCat.homeoOfIso
  invFun := TopCat.isoOfHomeo
  left_inv := TopCat.of_homeoOfIso
  right_inv := TopCat.of_isoOfHomeo

@[simp] theorem isoHomeoEquiv_apply (X Y : TopCat.{u}) (f : X ≅ Y) :
    isoHomeoEquiv X Y f = TopCat.homeoOfIso f := rfl

@[simp] theorem isoHomeoEquiv_apply_apply (X Y : TopCat.{u}) (f : X ≅ Y) (x : X) :
    isoHomeoEquiv X Y f x = f.hom x := rfl

@[simp] theorem isoHomeoEquiv_symm_apply (X Y : TopCat.{u}) (h : X ≃ₜ Y) :
    (isoHomeoEquiv X Y).symm h = TopCat.isoOfHomeo h := rfl

/-- Change both coordinates of a homeomorphism by specified homeomorphisms. -/
def homeoConjugate {A B X Y : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    (a : A ≃ₜ X) (b : B ≃ₜ Y) : (A ≃ₜ B) ≃ (X ≃ₜ Y) where
  toFun h := a.symm.trans (h.trans b)
  invFun h := a.trans (h.trans b.symm)
  left_inv h := by ext x; simp
  right_inv h := by ext x; simp

@[simp] theorem homeoConjugate_apply {A B X Y : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    (a : A ≃ₜ X) (b : B ≃ₜ Y) (h : A ≃ₜ B) (x : X) :
    homeoConjugate a b h x = b (h (a.symm x)) := rfl

@[simp] theorem homeoConjugate_symm_apply {A B X Y : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    (a : A ≃ₜ X) (b : B ≃ₜ Y) (h : X ≃ₜ Y) (x : A) :
    (homeoConjugate a b).symm h x = b.symm (h (a x)) := rfl

end Wormholes.Spatial
