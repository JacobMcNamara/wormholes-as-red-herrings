module

public import Wormholes.SpatialOutwardConjugateDagger

/-!
# The transpose N̄† of a bordism

Compare the boundary identifications of N̄† with those obtained
by reversing the arrow of time on both boundaries of N and using
(ρ^∨)⁻¹. The two twists cancel by naturality across N, (3.23)–(3.24).
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory

universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} (hermitianData : Boundary.HermitianData Component)
    (hermitianLaws : hermitianData.HermitianLaws)
  {A B : Boundary.{w} Component}

include hermitianLaws in
private theorem transpose_leg (X : Component) (f : hermitianData.reverseArrowOfTime.obj X ⟶
    hermitianData.bar.obj X)
    (hf : f ≫ hermitianData.dualRho X = 𝟙 (hermitianData.reverseArrowOfTime.obj X)) :
    hermitianData.reverseArrowOfTime.map (eqToHom (Functor.congr_obj hermitianData.bar_sq X).symm) ≫
        Groupoid.inv (hermitianData.rho.hom.app (hermitianData.bar.obj X)) =
      f ≫ hermitianData.twistIso.hom.app (hermitianData.bar.obj X) := by
  have hk : hermitianData.reverseArrowOfTime.map (hermitianData.twistOnComponent X) ≫
    Groupoid.inv (hermitianData.rho.hom.app (hermitianData.bar.obj X)) = f := by
    apply (cancel_mono (hermitianData.dualRho X)).mp
    rw [hf, hermitianData.dualRho_eq_rhoAtBar_comp_invTwist, Boundary.HermitianData.rhoAtBar_comp_invTwist,
      Category.assoc,
      ← Category.assoc (Groupoid.inv _), Groupoid.inv_comp, Category.id_comp,
      ← hermitianData.reverseArrowOfTime.map_comp, Groupoid.comp_inv, hermitianData.reverseArrowOfTime.map_id]
  erw [← hermitianData.twist_twistOnComponent hermitianLaws, hermitianData.reverseArrowOfTime.map_comp,
    Category.assoc, hk, hermitianLaws.reverseArrowOfTime_twist]
  exact (hermitianData.twistIso.hom.naturality f).symm

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

include hermitianLaws in
theorem transpose_invDualRho_twist (A : Boundary.{w} Component) :
    hermitianData.inverseDualIso (eqToHom (hermitianData.bar_sq_at rfl A)) ≫
      Groupoid.inv (hermitianData.rhoAt rfl (conjugateBoundary A)) =
      invDualRho hermitianData A ≫ Boundary.twist hermitianData.twistIso (conjugateBoundary A) := by
  rw [rho_family]
  exact transpose_leg hermitianData.onFamily (hermitianData.family_laws hermitianLaws) A
    (invDualRho hermitianData A) (invDualRho_dualRho hermitianData A)

variable (regionConjugation : RegionConjugation boundaryFunctor (Boundary.map hermitianData.bar))

theorem dagger_bar_transpose (he : TwistExtends boundaryFunctor hermitianData)
    (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    dagger hermitianData hermitianLaws regionConjugation (bar hermitianData hermitianLaws regionConjugation
      x) = change hermitianData (invDualRho hermitianData B) (invDualRho hermitianData A)
      (reverse hermitianData A B x) := by
  rw [dagger, bar_bar, reverse_change, change_comp, transpose_invDualRho_twist hermitianData hermitianLaws,
    transpose_invDualRho_twist hermitianData hermitianLaws, ← change_comp,
      simultaneous hermitianData hermitianLaws he]

end Wormholes.Spatial.Germ.Outward
