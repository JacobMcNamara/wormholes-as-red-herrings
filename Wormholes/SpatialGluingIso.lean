module

public import Wormholes.SpatialGluingAndUnion

/-!
# Replacing regions by isomorphic representatives

Precompose the inclusions of a coproduct or pushout with the
isomorphisms. The new diagram has the same universal property.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps

universe w u v e h

variable {E : Type e} [Category.{h} E] {M N M' N' : E}

def UnionCone.rebase (x : UnionCone M N) (i : M ≅ M') (j : N ≅ N') : UnionCone M' N' where
  apex := x.apex
  leftMap := i.inv ≫ x.leftMap
  rightMap := j.inv ≫ x.rightMap
  universal := by
    intro T p q
    obtain ⟨w,⟨hl,hr⟩,_⟩ := x.universal (i.hom ≫ p) (j.hom ≫ q)
    refine ⟨w, ⟨?_,?_⟩,?_⟩
    · rw [Category.assoc, hl, Iso.inv_hom_id_assoc]
    · rw [Category.assoc, hr, Iso.inv_hom_id_assoc]
    · rintro z ⟨zl,zr⟩
      apply x.ext
      · rw [hl, ← zl, Category.assoc, Iso.hom_inv_id_assoc]
      · rw [hr, ← zr, Category.assoc, Iso.hom_inv_id_assoc]

variable {Component : Type u} [Groupoid.{v} Component] {componentFunctor : Component ⥤ E}
  {A : Boundary.{w} Component}
  {a : ComponentMaps componentFunctor A M} {b : ComponentMaps componentFunctor A N}

def BoundaryPushout.rebase (x : BoundaryPushout a b) (i : M ≅ M') (j : N ≅ N') :
    BoundaryPushout (post componentFunctor a i.hom) (post componentFunctor b j.hom) where
  apex := x.apex
  leftMap := i.inv ≫ x.leftMap
  rightMap := j.inv ≫ x.rightMap
  match_ends := by
    rw [← post_comp, ← post_comp, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, x.match_ends]
  universal := by
    intro T p q h
    obtain ⟨w,⟨hl,hr⟩,_⟩ := x.universal (i.hom ≫ p) (j.hom ≫ q) (by
      rw [post_comp, post_comp, h])
    refine ⟨w, ⟨?_,?_⟩,?_⟩
    · rw [Category.assoc, hl, Iso.inv_hom_id_assoc]
    · rw [Category.assoc, hr, Iso.inv_hom_id_assoc]
    · rintro z ⟨zl,zr⟩
      apply x.ext
      · rw [hl, ← zl, Category.assoc, Iso.hom_inv_id_assoc]
      · rw [hr, ← zr, Category.assoc, Iso.hom_inv_id_assoc]

end Wormholes.Spatial.Germ.Outward
