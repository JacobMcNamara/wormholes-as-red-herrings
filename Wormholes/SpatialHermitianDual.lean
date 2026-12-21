module

public import Wormholes.SpatialBoundaryComparison

/-!
# The dual of the Hermitian structure

Express (ρ_A^∨)⁻¹ in terms of ρ at the dual object using the
equations of Appendix A in the Pin⁺ convention. In Lean the two
uses of B^∨∨ = B can have different arguments.
-/

@[expose] public section

namespace Wormholes.Spatial

open CategoryTheory
universe u v

variable {Component : Type u} [Groupoid.{v} Component]

theorem hermitian_dual (T : Component ⥤ Component) (ht : T ⋙ T = 𝟭 Component) {X Y Z : Component}
    (f : X ⟶ T.obj Y) (g : Y ⟶ T.obj Z) (k : X ⟶ Z)
    (h : f ≫ T.map g = k ≫ eqToHom (Functor.congr_obj ht Z).symm) :
    eqToHom (Functor.congr_obj ht Y).symm ≫ Groupoid.inv (T.map f) =
      g ≫ T.map (Groupoid.inv k) := by
  have hg : T.map (T.map g) = eqToHom (Functor.congr_obj ht Y) ≫ g ≫
      eqToHom (Functor.congr_obj ht (T.obj Z)).symm :=
    Functor.congr_hom ht g
  have hk : T.map f ≫ eqToHom (Functor.congr_obj ht Y) ≫ g = T.map k := by
    apply (cancel_mono (eqToHom (Functor.congr_obj ht (T.obj Z)).symm)).mp
    have h' := T.congr_map h
    rw [T.map_comp, T.map_comp, eqToHom_map T, hg] at h'
    rw [Category.assoc, Category.assoc]
    exact h'
  apply (cancel_mono (T.map k)).mp
  rw [Category.assoc, Category.assoc g, ← T.map_comp, Groupoid.inv_comp, T.map_id,
    Category.comp_id, ← hk, ← Category.assoc (Groupoid.inv _), Groupoid.inv_comp,
    Category.id_comp, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

end Wormholes.Spatial
