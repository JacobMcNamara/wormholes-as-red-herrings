module

public import Wormholes.SpatialBoundaryComparison
public import Mathlib.CategoryTheory.Whiskering

/-!
# The twist automorphism θ (§3.2, Pin⁺ convention)

The formula θ_X = (ρ_{X̄}^∨)⁻¹ ∘ ρ_X, using X̄̄ = X and X^∨∨ = X, defines a
natural automorphism of the identity on the groupoid. It determines
θ uniquely. In the proof B is conjugation and T acts by u ↦ (u^∨)⁻¹.

Extending θ across all bordisms is the separate condition of §3.2.1.
See `BoundaryTwistsExtend` in SourceBoundaryTwists.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary.HermitianData

open CategoryTheory
universe u v

variable {Component : Type u} [Groupoid.{v} Component]
  (B T : Component ⥤ Component) (hb : B ⋙ B = 𝟭 Component) (ht : T ⋙ T = 𝟭 Component) (ρ : 𝟭 Component ≅ B ⋙ T)

include hb ht in
theorem inverseDualTarget : (B ⋙ (B ⋙ T)) ⋙ T = 𝟭 Component := by
  rw [Functor.assoc, Functor.assoc, ht, Functor.comp_id, hb]

/-- Apply T to ρ at the conjugate object, compose with ρ at X
and identify the target with X. This is the twist θ_X. -/
def inverseDualTwist : 𝟭 Component ≅ 𝟭 Component :=
  ρ ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft B ρ) T ≪≫
    eqToIso (inverseDualTarget B T hb ht)

theorem inverseDualTwist_spec (X : Component) :
    ρ.hom.app X ≫ T.map (ρ.hom.app (B.obj X)) =
      (inverseDualTwist B T hb ht ρ).hom.app X ≫
        eqToHom (Functor.congr_obj hb X).symm ≫
        eqToHom (Functor.congr_obj ht (B.obj (B.obj X))).symm := by
  change _ = (ρ.hom.app X ≫ T.map (ρ.hom.app (B.obj X)) ≫
    (eqToHom (inverseDualTarget B T hb ht)).app X) ≫ _
  rw [eqToHom_app, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans]
  erw [eqToHom_refl, Category.comp_id]

/-- Construct the Hermitian data, including θ and its naturality on
the groupoid, from the two involutions and ρ. -/
def ofRho : HermitianData Component where
  bar := B
  reverseArrowOfTime := T
  rho := ρ
  bar_sq := hb
  reverseArrowOfTime_sq := ht
  twistIso := inverseDualTwist B T hb ht ρ
  inverseDualCompRho_eq_twist := inverseDualTwist_spec B T hb ht ρ

/-- Any twist satisfying the inverse-dual equation is the one above. -/
theorem inverseDualTwist_eq (hermitianData : HermitianData Component) :
    inverseDualTwist hermitianData.bar hermitianData.reverseArrowOfTime hermitianData.bar_sq
      hermitianData.reverseArrowOfTime_sq hermitianData.rho = hermitianData.twistIso := by
  apply Iso.ext
  ext X
  have h := (inverseDualTwist_spec hermitianData.bar hermitianData.reverseArrowOfTime hermitianData.bar_sq
    hermitianData.reverseArrowOfTime_sq hermitianData.rho X).symm.trans
    (hermitianData.inverseDualCompRho_eq_twist X)
  exact (cancel_mono _).mp h

end Wormholes.Spatial.Boundary.HermitianData
