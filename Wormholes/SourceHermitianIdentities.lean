module

public import Wormholes.SpatialHermitianConjugate

/-!
# Consequences of the Pin⁺ identities for ρ and θ

The definition θ_X = (ρ_{X̄}^∨)⁻¹ ∘ ρ_X implies that conjugation
and duality preserve θ. Applying ρ_{X̄^∨} ∘ ρ_X = id_X at two
objects gives θ² = 1, (3.20). The same identity and naturality
of ρ imply that conjugation and duality commute. In these proofs
`D X` denotes X̄^∨ and `dualFunctor` sends u to (u^∨)⁻¹.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary.HermitianData

open CategoryTheory

universe u v
variable {Component : Type u} [Groupoid.{v} Component] (hermitianData : HermitianData Component)

local notation "barFunctor" => hermitianData.bar
local notation "dualFunctor" => hermitianData.reverseArrowOfTime
local notation "ρ" => hermitianData.rho.hom.app
local notation "θ" => hermitianData.twistIso.hom.app
local notation "D" => Functor.obj (hermitianData.bar ⋙ hermitianData.reverseArrowOfTime)

private theorem inverseDualRhoTarget (X : Component) : (dualFunctor).obj (D ((barFunctor).obj X)) = X :=
  (Functor.congr_obj hermitianData.reverseArrowOfTime_sq ((barFunctor).obj ((barFunctor).obj X))).trans
    (Functor.congr_obj hermitianData.bar_sq X)

private theorem twist_factor (X : Component) :
    θ X = ρ X ≫ (dualFunctor).map (ρ ((barFunctor).obj X)) ≫ eqToHom (hermitianData.inverseDualRhoTarget X) := by
  rw [← Category.assoc, hermitianData.inverseDualCompRho_eq_twist]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem reverseArrowOfTime_map_rho_heq {U V : Component} (h : U = V) :
    HEq ((dualFunctor).map (ρ U)) ((dualFunctor).map (ρ V)) := by
  subst V
  rfl

private theorem twist_heq {U V : Component} (h : U = V) :
    HEq (θ U) (θ V) := by
  subst V
  rfl

/-- Reversing the arrow of time interchanges the two factors of θ. -/
theorem dual_twist_of_inverseDualCompRho (X : Component) : (dualFunctor).map (θ X) =
    θ ((dualFunctor).obj X) := by
  let Y := (barFunctor).obj X
  let Z := (dualFunctor).obj ((dualFunctor).obj Y)
  have e : Z = Y := Functor.congr_obj hermitianData.reverseArrowOfTime_sq Y
  have k : (dualFunctor).obj ((dualFunctor).obj (D Y)) = D Y :=
    Functor.congr_obj hermitianData.reverseArrowOfTime_sq (D Y)
  have hn : θ ((dualFunctor).obj X) ≫ (dualFunctor).map (ρ X) = (dualFunctor).map (ρ X) ≫ θ Z :=
    (hermitianData.twistIso.hom.naturality ((dualFunctor).map (ρ X))).symm
  apply (cancel_mono ((dualFunctor).map (ρ X))).mp
  rw [hn, hermitianData.twist_factor X, (dualFunctor).map_comp, (dualFunctor).map_comp, eqToHom_map,
    Category.assoc, Category.assoc, cancel_epi]
  apply eq_of_heq
  refine HEq.trans ?_ ((hermitianData.twist_heq e).symm)
  rw [hermitianData.twist_factor Y, ← Category.assoc (ρ Y), heq_comp_eqToHom_iff]
  refine heq_comp e k (e.trans (hermitianData.inverseDualRhoTarget Y).symm)
    (Functor.hcongr_hom hermitianData.reverseArrowOfTime_sq (ρ Y)) ?_
  rw [eqToHom_comp_heq_iff]
  exact hermitianData.reverseArrowOfTime_map_rho_heq (Functor.congr_obj hermitianData.bar_sq X).symm

/-- Use naturality of ρ to deduce that conjugation preserves θ. -/
theorem bar_twist_of_inverseDualCompRho (X : Component) : (barFunctor).map (θ X) = θ ((barFunctor).obj X) := by
  have ht : (dualFunctor).map ((barFunctor).map (θ X)) = (dualFunctor).map (θ ((barFunctor).obj X)) := by
    rw [hermitianData.dual_twist_of_inverseDualCompRho]
    apply (cancel_epi (ρ X)).mp
    exact (hermitianData.rho.hom.naturality (θ X)).symm.trans (hermitianData.twistIso.hom.naturality (ρ X)).symm
  exact (show ((dualFunctor) ⋙ (dualFunctor)).Faithful by rw [hermitianData.reverseArrowOfTime_sq]; infer_instance).map_injective
    ((dualFunctor).congr_map ht)

@[reassoc] private theorem reverseArrowOfTime_pair {Z W : Component} (h : D Z = W) (k : (dualFunctor).obj Z = (dualFunctor).obj (D W))
    (e : Z = D (D Z)) (hr : ρ Z ≫ ρ (D Z) = eqToHom e) :
    (dualFunctor).map (ρ Z) ≫ eqToHom (congrArg (dualFunctor).obj h) ≫ (dualFunctor).map (ρ W) = eqToHom k := by
  subst W
  rw [eqToHom_refl, Category.id_comp, ← (dualFunctor).map_comp, hr, eqToHom_map]

/-- Apply ρ_{X̄^∨} ∘ ρ_X = id_X twice to cancel the factors in θ². -/
theorem twist_square_of_doubleRho (e : ∀ X, X = D (D X))
    (hr : ∀ X, ρ X ≫ ρ (D X) = eqToHom (e X)) (X : Component) :
    θ X ≫ θ X = 𝟙 X := by
  let Z := (barFunctor).obj (D X)
  have h : D Z = (barFunctor).obj X :=
    (congrArg (dualFunctor).obj (Functor.congr_obj hermitianData.bar_sq (D X))).trans
      (Functor.congr_obj hermitianData.reverseArrowOfTime_sq ((barFunctor).obj X))
  have k : (dualFunctor).obj Z = (dualFunctor).obj (D ((barFunctor).obj X)) :=
    (e X).symm.trans (hermitianData.inverseDualRhoTarget X).symm
  have hn : θ X ≫ ρ X = ρ X ≫ θ (D X) := (hermitianData.twistIso.hom.naturality (ρ X)).symm
  conv_lhs => rhs; rw [hermitianData.twist_factor X]
  rw [← Category.assoc, hn, hermitianData.twist_factor (D X), ← Category.assoc (ρ X), hr,
    Category.assoc, Category.assoc]
  erw [hermitianData.reverseArrowOfTime_pair_assoc h k _ (hr Z)]
  simp only [eqToHom_trans, eqToHom_refl, Functor.id_obj]

/-- The order and preservation identities for θ follow from the
equation for the two successive Hermitian structures. -/
theorem hermitianLaws_of_doubleRho (hc : (barFunctor) ⋙ (dualFunctor) = (dualFunctor) ⋙ (barFunctor))
    (h : hermitianData.DoubleRhoIsIdentity hc) :
    hermitianData.HermitianLaws where
  comm := hc
  doubleRho_id := h
  square := hermitianData.twist_square_of_doubleRho
    (fun X => ((hermitianData.doubleRhoTarget hc X).trans (Functor.congr_obj hermitianData.bar_sq X)).symm)
    (fun X => by erw [(comp_eqToHom_iff ..).mp (h X), eqToHom_trans])
  reverseArrowOfTime_twist := hermitianData.dual_twist_of_inverseDualCompRho
  bar_twist := hermitianData.bar_twist_of_inverseDualCompRho

/-- The identity for ρ_{X̄^∨} ∘ ρ_X and naturality of ρ force the
functors to commute on objects and on morphisms. -/
theorem comm_of_doubleRho (e : ∀ X, X = D (D X))
    (hr : ∀ X, ρ X ≫ ρ (D X) = eqToHom (e X)) : (barFunctor) ⋙ (dualFunctor) = (dualFunctor) ⋙ (barFunctor) := by
  let F := (barFunctor) ⋙ (dualFunctor)
  have hn {X Y : Component} (f : X ⟶ Y) : f ≫ ρ Y = ρ X ≫ F.map f :=
    hermitianData.rho.hom.naturality f
  have hs : F ⋙ F = 𝟭 Component := by
    refine CategoryTheory.Functor.ext (fun X => (e X).symm) ?_
    intro X Y f
    change F.map (F.map f) = eqToHom (e X).symm ≫ f ≫ eqToHom (e Y)
    apply (eqToHom_comp_iff (e X) _ _).mp
    rw [← hr X, ← hr Y, ← Category.assoc f, hn f, Category.assoc, Category.assoc, hn]
  have hi : F ⋙ ((dualFunctor) ⋙ (barFunctor)) = 𝟭 Component := by
    change ((barFunctor) ⋙ ((dualFunctor) ⋙ (dualFunctor))) ⋙ (barFunctor) = _
    rw [hermitianData.reverseArrowOfTime_sq, Functor.comp_id, hermitianData.bar_sq]
  calc
    F = F ⋙ (F ⋙ ((dualFunctor) ⋙ (barFunctor))) := by rw [hi, Functor.comp_id]
    _ = (dualFunctor) ⋙ (barFunctor) := by
      change (F ⋙ F) ⋙ ((dualFunctor) ⋙ (barFunctor)) = _
      rw [hs, Functor.id_comp]

/-- Given `HermitianData`, the identities in `HermitianLaws` together
are equivalent to ρ_{X̄^∨} ∘ ρ_X = id_X using the indicated equalities. -/
theorem hermitianLaws_iff :
    hermitianData.HermitianLaws ↔ ∃ e : ∀ X, X = D (D X), ∀ X, ρ X ≫ ρ (D X) = eqToHom (e X) := by
  constructor
  · intro L
    exact ⟨fun X => ((hermitianData.doubleRhoTarget L.comm X).trans (Functor.congr_obj hermitianData.bar_sq
      X)).symm,
      fun X => by erw [(comp_eqToHom_iff ..).mp (L.doubleRho_id X), eqToHom_trans]⟩
  · rintro ⟨e,hr⟩
    apply hermitianData.hermitianLaws_of_doubleRho (hermitianData.comm_of_doubleRho e hr)
    intro X
    erw [hr X, eqToHom_trans]

end Wormholes.Spatial.Boundary.HermitianData
