module

public import Wormholes.SpatialGluingAndUnion
public import Mathlib.CategoryTheory.Equivalence

/-!
# An equivalence preserves gluing along a common boundary

Transport the universal property of the pushout and the two maps
from the original regions along an equivalence of categories.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory

universe w u v e h

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  (K : E ≌ E) (b : Component ⥤ Component) (componentFunctor : Component ⥤ E)
    (ρ : b ⋙ componentFunctor ≅ componentFunctor ⋙ K.functor)
  {A : Boundary.{w} Component} {M N T : E}

namespace ComponentMaps

/-- Transport each component, using the given isomorphism on the boundary. -/
def conjugate (a : ComponentMaps componentFunctor A M) :
    ComponentMaps componentFunctor ((Boundary.map b).obj A) (K.functor.obj M) :=
  fun i => ρ.hom.app (A.piece i) ≫ K.functor.map (a i)

theorem post_conjugate (a : ComponentMaps componentFunctor A M) (f : M ⟶ T) :
    post componentFunctor (conjugate K b componentFunctor ρ a) (K.functor.map f) =
      conjugate K b componentFunctor ρ (post componentFunctor a f) := by
  funext i
  change (ρ.hom.app (A.piece i) ≫ K.functor.map (a i)) ≫ K.functor.map f =
    ρ.hom.app (A.piece i) ≫ K.functor.map (a i ≫ f)
  rw [K.functor.map_comp, Category.assoc]

end ComponentMaps

open ComponentMaps

namespace BoundaryPushout

/-- Represent a test map in the original category using the counit. -/
private def descend (f : K.functor.obj M ⟶ T) : M ⟶ K.inverse.obj T :=
  K.fullyFaithfulFunctor.preimage (f ≫ K.counitIso.inv.app T)

private theorem descend_map (f : K.functor.obj M ⟶ T) :
    K.functor.map (descend K f) = f ≫ K.counitIso.inv.app T :=
  K.fullyFaithfulFunctor.map_preimage _

private theorem descend_restore (f : K.functor.obj M ⟶ T) :
    K.functor.map (descend K f) ≫ K.counitIso.hom.app T = f := by
  rw [descend_map, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id f

/-- The equivalence takes the boundary pushout to a boundary pushout. -/
def transfer {a : ComponentMaps componentFunctor A M} {d : ComponentMaps componentFunctor A N}
    (p : BoundaryPushout a d) :
    BoundaryPushout (conjugate K b componentFunctor ρ a) (conjugate K b componentFunctor ρ d) where
  apex := K.functor.obj p.apex
  leftMap := K.functor.map p.leftMap
  rightMap := K.functor.map p.rightMap
  match_ends := by rw [post_conjugate, post_conjugate, p.match_ends]
  universal := by
    intro T f g hf
    have hh : post componentFunctor a (descend K f) = post componentFunctor d (descend K g) := by
      funext i
      have h : (ρ.hom.app (A.piece i) ≫ K.functor.map (a i)) ≫ f =
          (ρ.hom.app (A.piece i) ≫ K.functor.map (d i)) ≫ g := congrFun hf i
      rw [Category.assoc, Category.assoc, cancel_epi] at h
      apply K.functor.map_injective
      change K.functor.map (a i ≫ descend K f) = K.functor.map (d i ≫ descend K g)
      rw [K.functor.map_comp, K.functor.map_comp, descend_map, descend_map,
        ← Category.assoc, ← Category.assoc, h]
    obtain ⟨k, ⟨hl, hr⟩, hu⟩ := p.universal _ _ hh
    refine ⟨K.functor.map k ≫ K.counitIso.hom.app T, ⟨?_, ?_⟩, ?_⟩
    · rw [← Category.assoc, ← K.functor.map_comp, hl, descend_restore]
    · rw [← Category.assoc, ← K.functor.map_comp, hr, descend_restore]
    · rintro z ⟨zl, zr⟩
      have hz : descend K z = k := by
        apply hu
        constructor
        · apply K.functor.map_injective
          rw [K.functor.map_comp, descend_map, descend_map, ← Category.assoc, zl]
        · apply K.functor.map_injective
          rw [K.functor.map_comp, descend_map, descend_map, ← Category.assoc, zr]
      rw [← hz, descend_restore]

end BoundaryPushout

end Wormholes.Spatial.Germ.Outward
