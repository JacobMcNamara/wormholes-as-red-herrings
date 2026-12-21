module

public import Wormholes.MultiplierProduct
public import Wormholes.Cylinders

/-!
# A nonzero idempotent fixes a nonzero self-adjoint Hilbert–Schmidt morphism

If T ∶ A → A in (7.23) is nonzero, choose X and x ∈ 𝒞_BU^HS(X → A)
with f = T_X x ≠ 0. Idempotence and right linearity imply
T_A(f ∘ f†) = f ∘ f†. Faithfulness of the regular representation
shows f ∘ f† ≠ 0. Rescaling gives regular operator norm one.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) (cylinders :
    bordisms.CylinderSemigroup)

include cylinders

/-- f ∘ f† ≠ 0 for every nonzero Hilbert–Schmidt morphism f. -/
theorem compose_dagger_self_ne_zero (f : bordisms.HSHom partitionFunction A B) (hf : f ≠ 0) :
    compose partitionFunction traceFolds B A B f (bordisms.dagger partitionFunction f) ≠ 0 := by
  intro hz
  let L := compose partitionFunction traceFolds A A B f
  have hLL : L.comp L.adjoint = 0 := by
    rw [show L.adjoint = compose partitionFunction traceFolds A B A (bordisms.dagger partitionFunction
      f) from compose_adjoint partitionFunction traceFolds A f]
    apply ContinuousLinearMap.ext
    intro x
    change compose partitionFunction traceFolds A A B f (compose partitionFunction traceFolds A B A
      (bordisms.dagger partitionFunction f) x) = 0
    rw [← compose_assoc, hz, map_zero, zero_apply]
  have hLa : L.adjoint = 0 := ContinuousLinearMap.adjoint_comp_self_eq_zero_iff.mp
    (by simpa only [ContinuousLinearMap.adjoint_adjoint] using hLL)
  have hL : L = 0 := by
    have H := congrArg ContinuousLinearMap.adjoint hLa
    simpa only [ContinuousLinearMap.adjoint_adjoint, map_zero] using H
  apply hf
  apply left_faithful partitionFunction traceFolds cylinders
  simpa only [map_zero] using hL

/-- A nonzero idempotent T fixes a nonzero self-adjoint element
of 𝒞_BU^HS(A → A), even if T was first detected on 𝒞_BU^HS(X → A). -/
theorem exists_selfadjoint_in_corner {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (hT : InBicommutant partitionFunction traceFolds leftFamily) (hid : ∀ X x, leftFamily X (leftFamily X x) =
      leftFamily X x) (hne : leftFamily ≠ 0) :
    ∃ a : bordisms.HSHom partitionFunction A A, a ≠ 0 ∧ bordisms.dagger partitionFunction a = a ∧
      leftFamily A a = a := by
  have hn : ∃ (X : Obj) (x : bordisms.HSHom partitionFunction X A), leftFamily X x ≠ 0 := by
    by_contra! hh
    apply hne
    funext X
    apply ContinuousLinearMap.ext
    intro x
    exact hh X x
  obtain ⟨X, x, hx⟩ := hn
  refine ⟨compose partitionFunction traceFolds A X A (leftFamily X x) (bordisms.dagger partitionFunction
    (leftFamily X x)),
    compose_dagger_self_ne_zero partitionFunction traceFolds cylinders _ hx, ?_, ?_⟩
  · rw [dagger_compose, bordisms.dagger_invol]
  · rw [multiplier_compose partitionFunction traceFolds hT, hid X x]

/-- The self-adjoint vector in the corner can be chosen with regular
left-composition operator norm exactly one. -/
theorem exists_normalized_selfadjoint_in_corner {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (hT : InBicommutant partitionFunction traceFolds leftFamily) (hid : ∀ X x, leftFamily X (leftFamily X x) =
      leftFamily X x) (hne : leftFamily ≠ 0) :
    ∃ a : bordisms.HSHom partitionFunction A A, a ≠ 0 ∧ bordisms.dagger partitionFunction a = a ∧
      leftFamily A a = a ∧
      ‖compose partitionFunction traceFolds A A A a‖ = 1 := by
  obtain ⟨a, ha, hdag, hfix⟩ := exists_selfadjoint_in_corner partitionFunction traceFolds cylinders hT hid hne
  have hL : compose partitionFunction traceFolds A A A a ≠ 0 := by
    intro hz
    apply ha
    apply left_faithful partitionFunction traceFolds cylinders
    simpa only [map_zero] using hz
  have hn : ‖compose partitionFunction traceFolds A A A a‖ ≠ 0 := norm_ne_zero_iff.mpr hL
  let c : ℂ := ((‖compose partitionFunction traceFolds A A A a‖⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast inv_ne_zero hn
  refine ⟨c • a, smul_ne_zero hc ha, ?_, ?_, ?_⟩
  · simp [c, map_smulₛₗ, hdag]
  · rw [map_smul, hfix]
  · rw [map_smul, norm_smul]
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ hn

end Wormholes.TracePairingData
