module

public import Wormholes.SpatialGluingAndUnion

/-!
# Gluing three regions

Maps from either successive pushout correspond to three maps
agreeing on both shared boundaries. This gives an isomorphism
compatible with all three inclusions.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps

universe w u v e h

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {componentFunctor : Component ⥤ E} {A B : Boundary.{w} Component} {M N Q : E}
  {a : ComponentMaps componentFunctor A M} {b : ComponentMaps componentFunctor A N}
    {c : ComponentMaps componentFunctor B N} {d : ComponentMaps componentFunctor B Q}

theorem BoundaryPushout.associate (x : BoundaryPushout a b) (y : BoundaryPushout (post componentFunctor c
    x.rightMap) d)
    (u : BoundaryPushout c d) (v : BoundaryPushout a (post componentFunctor b u.leftMap)) :
    ∃ α : y.apex ≅ v.apex, (x.leftMap ≫ y.leftMap) ≫ α.hom = v.leftMap ∧ y.rightMap ≫ α.hom = u.rightMap ≫
      v.rightMap := by
  obtain ⟨p, ⟨pl, pr⟩, _⟩ := x.universal v.leftMap (u.leftMap ≫ v.rightMap) (by
    rw [post_comp]
    exact v.match_ends)
  obtain ⟨φ, ⟨φl, φr⟩, _⟩ := y.universal p (u.rightMap ≫ v.rightMap) (by
    rw [← post_comp, pr]
    exact u.comm v.rightMap)
  obtain ⟨q, ⟨ql, qr⟩, _⟩ := u.universal (x.rightMap ≫ y.leftMap) y.rightMap (by
    rw [post_comp]
    exact y.match_ends)
  obtain ⟨ψ, ⟨ψl, ψr⟩, _⟩ := v.universal (x.leftMap ≫ y.leftMap) q (by
    rw [← post_comp, ql]
    exact x.comm y.leftMap)
  have hφ : φ ≫ ψ = 𝟙 y.apex := by
    apply y.ext
    · rw [← Category.assoc, φl, Category.comp_id]
      apply x.ext
      · rw [← Category.assoc, pl, ψl]
      · rw [← Category.assoc, pr, Category.assoc, ψr, ql]
    · rw [← Category.assoc, φr, Category.assoc, ψr, qr, Category.comp_id]
  have hψ : ψ ≫ φ = 𝟙 v.apex := by
    apply v.ext
    · rw [← Category.assoc, ψl, Category.assoc, φl, pl, Category.comp_id]
    · rw [← Category.assoc, ψr, Category.comp_id]
      apply u.ext
      · rw [← Category.assoc, ql, Category.assoc, φl, pr]
      · rw [← Category.assoc, qr, φr]
  exact ⟨⟨φ, ψ, hφ, hψ⟩, by change (x.leftMap ≫ y.leftMap) ≫ φ = _; rw [Category.assoc, φl, pl], φr⟩

end Wormholes.Spatial.Germ.Outward
