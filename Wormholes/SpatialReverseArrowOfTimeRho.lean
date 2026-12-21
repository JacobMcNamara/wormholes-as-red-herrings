module

public import Wormholes.SpatialBoundaryComparison

/-!
# The Hermitian structure on the dual spatial manifold B^∨

On isomorphisms write T(f) = (f^∨)⁻¹. Thus T reverses the arrow
of time on objects and is covariant. Applying naturality of ρ
to ρ_B and conjugating, we obtain the equation at B^∨ from
the equation at B̄.
-/

public section

namespace Wormholes.Spatial

open CategoryTheory
universe u v

variable {Component : Type u} [Groupoid.{v} Component]
  (B T : Component ⥤ Component) (θ : 𝟭 Component ≅ 𝟭 Component) (R : 𝟭 Component ≅ B ⋙ T)

private theorem twisted_rho_heq {Y Z : Component} (e : Y = Z) :
    HEq (θ.hom.app Y ≫ R.hom.app Y) (θ.hom.app Z ≫ R.hom.app Z) := by
  subst Z
  rfl

/-- The twist in the formula for T(ρ_B) follows from that
for the conjugate of ρ_B. Conjugation is involutive and commutes
with duality. -/
theorem reverseArrowOfTime_map_rho_of_bar_rho (hb : B ⋙ B = 𝟭 Component) (hc : B ⋙ T = T ⋙ B)
    (h : ∀ X, B.map (R.hom.app X) =
      θ.hom.app (B.obj X) ≫ R.hom.app (B.obj X) ≫ eqToHom (Functor.congr_obj hc (B.obj X)))
    (X : Component) :
    T.map (R.hom.app X) = θ.hom.app (T.obj X) ≫ R.hom.app (T.obj X) ≫
      T.map (eqToHom (Functor.congr_obj hc X).symm) := by
  have hr : T.map (B.map (R.hom.app X)) = R.hom.app (T.obj (B.obj X)) := by
    apply (cancel_epi (R.hom.app X)).mp
    exact (R.hom.naturality (R.hom.app X)).symm
  have hf : (B ⋙ T) ⋙ B = T := by
    rw [hc]
    change T ⋙ (B ⋙ B) = T
    rw [hb, Functor.comp_id]
  have ht : HEq (B.map (T.map (B.map (R.hom.app X)))) (T.map (R.hom.app X)) :=
    Functor.hcongr_hom hf (R.hom.app X)
  rw [hr, h, ← Category.assoc] at ht
  rw [eqToHom_map, ← Category.assoc]
  apply eq_of_heq
  rw [heq_comp_eqToHom_iff]
  exact ht.symm.trans ((comp_eqToHom_heq ..).trans
    (twisted_rho_heq B T θ R (Functor.congr_obj hf X)))

end Wormholes.Spatial
