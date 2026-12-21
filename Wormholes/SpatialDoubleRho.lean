module

public import Wormholes.SpatialBoundaryComparison

/-!
# The composite ρ_{Ā^∨} ∘ ρ_A is the identity

In the Pin⁺ convention the Hermitian structures at X and X̄^∨
are inverses. This equation on components (`DoubleRhoIsIdentity`)
gives the same equation on a finite disjoint union A, including ∅.
The proof displays the target as Ā̄. Thus the right side of
`doubleRho_eq_id` is the identification coming from A = Ā̄.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary.HermitianData

open CategoryTheory

universe w u v

variable {Component : Type u} [Groupoid.{v} Component] (hermitianData : HermitianData Component)
  {barObj : Boundary.{w} Component → Boundary.{w} Component} (e : barObj = (map hermitianData.bar).obj)
  (hc : hermitianData.bar ⋙ hermitianData.reverseArrowOfTime = hermitianData.reverseArrowOfTime ⋙
    hermitianData.bar)

include hc in
/-- The conjugate dual of X̄^∨ is X̄̄, by commutation of conjugation
and duality and the identification with the double dual. -/
theorem doubleRhoTarget (X : Component) :
    hermitianData.reverseArrowOfTime.obj (hermitianData.bar.obj (hermitianData.reverseArrowOfTime.obj
      (hermitianData.bar.obj X))) = hermitianData.bar.obj (hermitianData.bar.obj X) :=
  (congrArg hermitianData.reverseArrowOfTime.obj (Functor.congr_obj hc (hermitianData.bar.obj X)).symm).trans
    (Functor.congr_obj hermitianData.reverseArrowOfTime_sq (hermitianData.bar.obj (hermitianData.bar.obj X)))

/-- The two successive Hermitian structures give the identity
after the indicated identifications. -/
def DoubleRhoIsIdentity (hc : hermitianData.bar ⋙ hermitianData.reverseArrowOfTime =
    hermitianData.reverseArrowOfTime ⋙ hermitianData.bar) : Prop :=
  ∀ X, (hermitianData.rho.hom.app X ≫ hermitianData.rho.hom.app (hermitianData.reverseArrowOfTime.obj
    (hermitianData.bar.obj X))) ≫
    eqToHom (hermitianData.doubleRhoTarget hc X) = eqToHom (Functor.congr_obj hermitianData.bar_sq X).symm

include e hc in
theorem commute_at (A : Boundary.{w} Component) : barObj (hermitianData.dual A) = hermitianData.dual
    (barObj A) := by
  subst barObj
  exact (Functor.congr_obj (map_commute hermitianData.bar hermitianData.reverseArrowOfTime hc) A).symm

include e hc in
theorem doubleRhoTargetAt (A : Boundary.{w} Component) :
    hermitianData.dual (barObj (hermitianData.dual (barObj A))) = barObj (barObj A) :=
  (congrArg hermitianData.dual (hermitianData.commute_at e hc (barObj A))).trans (hermitianData.dual_sq
    (barObj (barObj A)))

/-- The composite ρ_{Ā^∨} ∘ ρ_A with target Ā̄. -/
def doubleRho (hc : hermitianData.bar ⋙ hermitianData.reverseArrowOfTime = hermitianData.reverseArrowOfTime
    ⋙ hermitianData.bar) (A : Boundary.{w} Component) : A ⟶ barObj (barObj A) :=
  (hermitianData.rhoAt e A ≫ hermitianData.rhoAt e (hermitianData.dual (barObj A))) ≫
    eqToHom (hermitianData.doubleRhoTargetAt e hc A)

variable (h : hermitianData.DoubleRhoIsIdentity hc)

include h in
theorem doubleRho_eq_id (A : Boundary.{w} Component) :
    hermitianData.doubleRho e hc A = eqToHom (hermitianData.bar_sq_at e A) := by
  subst barObj
  let X := A.piece
  let Y := fun i => hermitianData.reverseArrowOfTime.obj (hermitianData.bar.obj (X i))
  let R := fun i => hermitianData.reverseArrowOfTime.obj (hermitianData.bar.obj (Y i))
  let Z := fun i => hermitianData.bar.obj (hermitianData.bar.obj (X i))
  let f := fun i => hermitianData.rho.hom.app (X i)
  let g := fun i => hermitianData.rho.hom.app (Y i)
  let k := fun i => eqToHom (hermitianData.doubleRhoTarget hc (X i))
  let l := fun i => eqToHom (Functor.congr_obj hermitianData.bar_sq (X i)).symm
  have hr (D : Boundary.{w} Component) : hermitianData.rhoAt rfl D = rhoFamily hermitianData.bar
    hermitianData.reverseArrowOfTime hermitianData.rho D :=
    Category.comp_id _
  have hk : (show family R ⟶ family Z from pointwise R Z k) =
      eqToHom (hermitianData.doubleRhoTargetAt rfl hc A) :=
    pointwise_eqToHom R Z (fun i => hermitianData.doubleRhoTarget hc (X i))
  have hl : (show family X ⟶ family Z from pointwise X Z l) =
      eqToHom (hermitianData.bar_sq_at rfl A) :=
    pointwise_eqToHom X Z (fun i => (Functor.congr_obj hermitianData.bar_sq (X i)).symm)
  unfold doubleRho
  rw [hr, hr, ← hk, ← hl]
  refine (congrArg (fun m : family X ⟶ family R => m ≫ pointwise R Z k)
    (pointwise_trans X Y R f g)).trans ?_
  refine (pointwise_trans X R Z (fun i => f i ≫ g i) k).trans ?_
  exact (pointwise_eq_iff X Z _ l).mpr (fun i => h (X i))

include h in
theorem twistAt_eq_twist_doubleRho (A : Boundary.{w} Component) :
    hermitianData.twistAt e A = twist hermitianData.twistIso A ≫ hermitianData.doubleRho e hc A := by
  rw [hermitianData.doubleRho_eq_id e hc h, hermitianData.twistAt_eq e]

include h in
theorem comparison_ratio (A : Boundary.{w} Component) (p : A ⟶ A) :
    hermitianData.twistAt e A = p ≫ hermitianData.doubleRho e hc A ↔ p = twist hermitianData.twistIso A := by
  rw [hermitianData.twistAt_eq_twist_doubleRho e hc h, cancel_mono, eq_comm]

end Wormholes.Spatial.Boundary.HermitianData
