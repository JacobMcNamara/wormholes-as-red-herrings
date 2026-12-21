module

public import Wormholes.SpatialDaggerBoundaryMaps
public import Wormholes.SourceGermConjugateTwice

/-!
# The twist on a germ of spacetime

Identify the germ for B̄ with the conjugate germ for B. Composition
of ρ_B with (ρ_{B̄}^∨)⁻¹ now gives θ_B on each component, as in the
Pin⁺ convention of §3.2. This calculation needs only the equation
defining θ_B.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps

universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A : Boundary.{w} Component} {M N : E} {hermitianData : Boundary.HermitianData Component} {componentFunctor :
    Component ⥤ E}
  (forgetArrow : ForgetArrowOfTime hermitianData componentFunctor) (K : E ≌ E)
    (δ : hermitianData.bar ⋙ componentFunctor ≅ componentFunctor ⋙ K.functor)
  (hk : K.functor ⋙ K.functor = 𝟭 E)

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

theorem daggerLeg_twist (hd : DoubleBar K hermitianData.bar componentFunctor δ hk hermitianData.bar_sq)
    (a : ComponentMaps componentFunctor A M) (a' : ComponentMaps componentFunctor (conjugateBoundary A) N)
    (r : M ⟶ K.functor.obj M) (r' : N ⟶ K.functor.obj N) (c : N ≅ K.functor.obj M)
    (hr : post componentFunctor a r = daggerLeg forgetArrow K δ a) (hr' : post componentFunctor a' r' =
      daggerLeg forgetArrow K δ a')
    (hc : post componentFunctor a' c.hom = conjugate K hermitianData.bar componentFunctor δ a) :
    post componentFunctor a (r ≫ c.inv ≫ r' ≫ K.functor.map c.hom ≫ eqToHom (Functor.congr_obj hk M)) =
      pull componentFunctor (Boundary.twist hermitianData.twistIso A) a := by
  have left : post componentFunctor a (r ≫ c.inv) = pull componentFunctor (hermitianData.rhoAt rfl A)
    (forgetArrow.incoming a') := by
    rw [post_comp, hr, daggerLeg, ← hc, post_pull, forgetArrow.post_incoming, ← post_comp,
      c.hom_inv_id, post_id]
  have right : post componentFunctor a' (r' ≫ K.functor.map c.hom ≫ eqToHom (Functor.congr_obj hk M)) =
      pull componentFunctor (hermitianData.rhoAt rfl (conjugateBoundary A))
        (forgetArrow.incoming (pull componentFunctor (eqToHom (hermitianData.bar_sq_at rfl A).symm) a)) := by
    rw [post_comp, hr', post_comp, daggerLeg_post, hc, daggerLeg, post_pull, forgetArrow.post_incoming,
      conjugate_twice K hermitianData.bar componentFunctor δ hk hermitianData.bar_sq hd]
  rw [← Category.assoc r, post_comp, left, post_pull, forgetArrow.post_incoming, right,
    ← forgetArrow.pull_invDualRho, ← pull_comp, ← pull_comp]
  have he : hermitianData.rhoAt rfl A ≫ invDualRho hermitianData (conjugateBoundary A) =
    hermitianData.twistAt rfl A := (Category.assoc _ _ _).symm
  rw [he, hermitianData.twistAt_eq, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

end Wormholes.Spatial.Germ.Outward
