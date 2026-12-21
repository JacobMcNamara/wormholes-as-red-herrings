module

public import Wormholes.SpatialBoundaryHermitianStructure

/-!
# Hermitian structures and the twist on finite disjoint unions

The dual X^∨ reverses the arrow of time (§3.1). The functor
`reverseArrowOfTime` acts on isomorphisms by u ↦ (u^∨)⁻¹.
The inverse is needed because duality reverses morphisms.
The Hermitian structure is ρ_X : X ⟶ X̄^∨. In the Pin⁺ convention,

    ρ_{X̄^∨} ∘ ρ_X = id_X,       (ρ_{X̄}^∨)⁻¹ ∘ ρ_X = θ_X.

`HermitianData` includes the second equation on each component.
`DoubleRhoIsIdentity` in SpatialDoubleRho expresses the first.
On a finite disjoint union A, `rhoAt` and `twistAt` give the
corresponding maps. The paper suppresses X̄̄ = X and X^∨∨ = X.
Lean uses `eqToHom` to insert these identifications, in particular
η_A : A ⟶ A^∨∨. Composition `f ≫ g` means g ∘ f.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary

open CategoryTheory
universe w u v

variable {Component : Type u} [Groupoid.{v} Component]


/-- The unitary structure on connected spatial objects gives ρ
and the twist θ, natural under unitary isomorphisms. Naturality
across all bordisms is a separate requirement of §3.2.1. -/
structure HermitianData (Component : Type u) [Groupoid.{v} Component] where
  bar : Component ⥤ Component
  reverseArrowOfTime : Component ⥤ Component
  twistIso : 𝟭 Component ≅ 𝟭 Component
  rho : 𝟭 Component ≅ bar ⋙ reverseArrowOfTime
  bar_sq : bar ⋙ bar = 𝟭 Component
  reverseArrowOfTime_sq : reverseArrowOfTime ⋙ reverseArrowOfTime = 𝟭 Component
  inverseDualCompRho_eq_twist : ∀ X, rho.hom.app X ≫ reverseArrowOfTime.map (rho.hom.app (bar.obj X)) =
    twistIso.hom.app X ≫ eqToHom (Functor.congr_obj bar_sq X).symm ≫
      eqToHom (Functor.congr_obj reverseArrowOfTime_sq (bar.obj (bar.obj X))).symm

namespace HermitianData

variable (hermitianData : HermitianData Component) {barObj : Boundary.{w} Component → Boundary.{w} Component}
  (e : barObj = (map hermitianData.bar).obj) (A : Boundary.{w} Component)

def dual : Boundary.{w} Component → Boundary.{w} Component := (map hermitianData.reverseArrowOfTime).obj

/-- The inverse dual (u^∨)⁻¹ : A^∨ ⟶ B^∨ of u : A ⟶ B. -/
def inverseDualIso {A B : Boundary.{w} Component} (u : A ⟶ B) : hermitianData.dual A ⟶ hermitianData.dual B :=
    (map hermitianData.reverseArrowOfTime).map u

theorem dual_sq : hermitianData.dual (hermitianData.dual A) = A :=
  Functor.congr_obj (map_involutive hermitianData.reverseArrowOfTime hermitianData.reverseArrowOfTime_sq) A

def eta : A ⟶ hermitianData.dual (hermitianData.dual A) := eqToHom (hermitianData.dual_sq A).symm

include e in
theorem bar_sq_at : A = barObj (barObj A) := by
  subst barObj
  exact (Functor.congr_obj (map_involutive hermitianData.bar hermitianData.bar_sq) A).symm

def rhoAt : A ⟶ hermitianData.dual (barObj A) :=
  rhoFamily hermitianData.bar hermitianData.reverseArrowOfTime hermitianData.rho A ≫
    eqToHom (congrArg hermitianData.dual (congrFun e A).symm)

/-- The twist θ_A = (ρ_{Ā}^∨)⁻¹ ∘ ρ_A with codomain written as Ā̄.
`twistAt_eq` identifies it with the componentwise twist. -/
def twistAt : A ⟶ barObj (barObj A) :=
  (hermitianData.rhoAt e A ≫ hermitianData.inverseDualIso (hermitianData.rhoAt e (barObj A))) ≫
    eqToHom (hermitianData.dual_sq (barObj (barObj A)))

theorem rhoAt_dual :
    hermitianData.rhoAt e A ≫ hermitianData.inverseDualIso (hermitianData.rhoAt e (barObj A)) =
      hermitianData.twistAt e A ≫ hermitianData.eta (barObj (barObj A)) := by
  rw [twistAt, eta, Category.assoc _ (eqToHom _), eqToHom_trans]
  exact (Category.comp_id _).symm

theorem twistAt_unique (k : A ⟶ barObj (barObj A)) :
    hermitianData.rhoAt e A ≫ hermitianData.inverseDualIso (hermitianData.rhoAt e (barObj A)) = k ≫
      hermitianData.eta (barObj (barObj A)) ↔ hermitianData.twistAt e A = k := by
  rw [rhoAt_dual, cancel_mono]

theorem twistAt_eq :
    hermitianData.twistAt e A = twist hermitianData.twistIso A ≫ eqToHom (hermitianData.bar_sq_at e A) := by
  apply (hermitianData.twistAt_unique e A _).mp
  subst barObj
  have hr (X : Boundary.{w} Component) : hermitianData.rhoAt rfl X = rhoFamily hermitianData.bar
    hermitianData.reverseArrowOfTime hermitianData.rho X :=
    Category.comp_id _
  rw [hr, hr, Category.assoc]
  exact rhoFamily_dual hermitianData.bar hermitianData.reverseArrowOfTime hermitianData.twistIso
    hermitianData.rho hermitianData.bar_sq hermitianData.reverseArrowOfTime_sq
    hermitianData.inverseDualCompRho_eq_twist A

end HermitianData

end Wormholes.Spatial.Boundary
