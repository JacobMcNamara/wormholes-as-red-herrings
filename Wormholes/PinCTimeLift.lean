module

public import Wormholes.PinCPhaseRotation

/-!
# Lifting a time-dependent line phase on overlaps

On a preconnected time domain, the value at a common initial time fixes
the lift. The frame and line overlap identities therefore lift to the
Pinᶜ transition functions without another choice of sign.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V]
  {I : Type*} [TopologicalSpace I] [PreconnectedSpace I] (t₀ : I)

theorem phaseLift_comp_unique (a : I → ℝ) (ha : Continuous a) (ha₀ : a t₀ = 0)
    (f : I → pinC V) (hf : Continuous f) (hf₀ : f t₀ = 1)
    (hp : ∀ t, project V (f t) = (1, Circle.exp (a t))) :
    f = phaseLift V ∘ a :=
  project_covering.eq_of_comp_eq hf (continuous_phaseLift.comp ha)
    (funext fun t => (hp t).trans (project_phaseLift (a t)).symm) t₀
    (by rw [Function.comp_apply, ha₀, phaseLift_zero, hf₀])

theorem phaseLift_comp_existsUnique (a : I → ℝ) (ha : Continuous a) (ha₀ : a t₀ = 0) :
    ∃! f : I → pinC V, Continuous f ∧ f t₀ = 1 ∧
      ∀ t, project V (f t) = (1, Circle.exp (a t)) := by
  refine ⟨phaseLift V ∘ a, ⟨continuous_phaseLift.comp ha, ?_, fun t => project_phaseLift (a t)⟩,
    fun f h => phaseLift_comp_unique t₀ a ha ha₀ f h.1 h.2.1 h.2.2⟩
  rw [Function.comp_apply, ha₀, phaseLift_zero]

theorem phaseLift_overlap (k : I → pinC V) (a c : I → ℝ)
    (hk : Continuous k) (ha : Continuous a) (hc : Continuous c)
    (ha₀ : a t₀ = 0) (hc₀ : c t₀ = 0)
    (hf : ∀ t, frame V (k t) = frame V (k t₀))
    (hl : ∀ t, Circle.exp (c t) * determinantCharacter V (k t) * (Circle.exp (a t))⁻¹ = determinantCharacter V (k t₀))
    (t : I) : k t₀ * phaseLift V (a t) = phaseLift V (c t) * k t := by
  have h₁ : Continuous (fun s => k t₀ * phaseLift V (a s)) :=
    continuous_const.mul (continuous_phaseLift.comp ha)
  have h₂ : Continuous (fun s => phaseLift V (c s) * k s) :=
    (continuous_phaseLift.comp hc).mul hk
  refine congrFun (project_covering.eq_of_comp_eq h₁ h₂ ?_ t₀ ?_) t
  · funext s
    simp only [Function.comp_apply, map_mul, project_phaseLift]
    apply Prod.ext
    · change frame V (k t₀) * 1 = 1 * frame V (k s)
      rw [mul_one, one_mul, hf s]
    · exact (mul_inv_eq_iff_eq_mul.mp (hl s)).symm
  · rw [ha₀, hc₀, phaseLift_zero, mul_one, one_mul]

end Wormholes.PinPlus.PinC
