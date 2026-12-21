module

public import Wormholes.SpatialGluingAndUnion
public import Wormholes.SpatialBoundaryInduction
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Gluing along a family of boundary components

If maps from the common boundary are determined by restriction
to its components, agreement on the components suffices to obtain
a map from the pushout. We also check the case of one component.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps

universe w u v e h

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {componentFunctor : Component ⥤ E} {A : Boundary.{w} Component} {M N Q T : E}

def BoundaryPushout.ofPushout {x : T ⟶ M} {y : T ⟶ N} {l : M ⟶ Q} {r : N ⟶ Q}
    (h : IsPushout x y l r) (a : ComponentMaps componentFunctor A T)
    (ha : ∀ {Z : E} {f g : T ⟶ Z}, post componentFunctor a f = post componentFunctor a g → f = g) :
    BoundaryPushout (post componentFunctor a x) (post componentFunctor a y) where
  apex := Q
  leftMap := l
  rightMap := r
  match_ends := by rw [← post_comp, ← post_comp, h.w]
  universal := by
    intro Z f g he
    have hz : x ≫ f = y ≫ g := ha (by rw [post_comp, post_comp, he])
    obtain ⟨k,hl,hr⟩ := h.exists_desc f g hz
    exact ⟨k,⟨hl,hr⟩,fun _ hv => h.hom_ext (hv.1.trans hl.symm) (hv.2.trans hr.symm)⟩

def BoundaryPushout.of_singleton (X : Component) {x : componentFunctor.obj X ⟶ M} {y : componentFunctor.obj X ⟶
    N}
    {l : M ⟶ Q} {r : N ⟶ Q} (h : IsPushout x y l r) :
    BoundaryPushout (componentFunctor := componentFunctor) (A := Boundary.singleton.{w} X) (fun _ => x)
      (fun _ => y) where
  apex := Q
  leftMap := l
  rightMap := r
  match_ends := funext fun _ => h.w
  universal := by
    intro Z f g he
    have hz : x ≫ f = y ≫ g := congrFun he PUnit.unit
    obtain ⟨k,hl,hr⟩ := h.exists_desc f g hz
    exact ⟨k,⟨hl,hr⟩,fun _ hv => h.hom_ext (hv.1.trans hl.symm) (hv.2.trans hr.symm)⟩

end Wormholes.Spatial.Germ.Outward
