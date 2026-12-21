module
public import Wormholes.MinimalProjector
public import Wormholes.ScalarCorner

/-!
# Simplicity of minimal projections

The dyadic extraction in a minimal corner has only one possible nonzero
support. Consequently every self-adjoint element of that corner has scalar
square, and the whole complex corner consists of scalars.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C X : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

variable (cylinders : bordisms.CylinderSemigroup) {leftFamily₁ leftFamily₂ :
  bordisms.LeftFamily partitionFunction A A}

include cylinders in
theorem hilbertSchmidt_of_minimal_support (hp : MinimalProjector partitionFunction traceFolds leftFamily₁)
    (hf : InBicommutant partitionFunction traceFolds leftFamily₂) (hs : Supported leftFamily₁ leftFamily₂) :
    ∃ a : bordisms.HSHom partitionFunction A A, regularL partitionFunction traceFolds a = leftFamily₂ := by
  obtain ⟨a, ha⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders hp
  refine ⟨leftFamily₂ A a, ?_⟩
  rw [multiplier_regularL_family partitionFunction traceFolds hf, ha]
  funext X
  exact ContinuousLinearMap.ext (hs.2 X)

theorem minimal_square_normalized (hp : MinimalProjector partitionFunction traceFolds leftFamily₁)
    (a : bordisms.HSHom partitionFunction A A) (hd : bordisms.dagger partitionFunction a = a)
      (hfix : leftFamily₁ A a = a)
    (hn : ‖compose partitionFunction traceFolds A A A a‖ = 1) (hs : Supported leftFamily₁
      (regularL partitionFunction traceFolds a)) :
    ∀ X x, regularL partitionFunction traceFolds a X (regularL partitionFunction traceFolds a X x) =
      leftFamily₁ X x := by
  obtain ⟨b, hb, hbne, hle, he⟩ := extremal_projector partitionFunction traceFolds hp.1.mem a hd hfix hn
  have hbp := hp.2.2 _ hb hle hbne
  have h := congrArg (regularL partitionFunction traceFolds) he
  rw [regularL_compose, regularL_compose, hbp] at h
  intro X x
  have hx := DFunLike.congr_fun (congrFun h X) x
  simp only [ContinuousLinearMap.comp_apply, hs.2] at hx
  exact hx

include cylinders in
theorem minimal_square_scalar (hp : MinimalProjector partitionFunction traceFolds leftFamily₁)
    (hf : InBicommutant partitionFunction traceFolds leftFamily₂)
    (hs : Supported leftFamily₁ leftFamily₂) (hself : ∀ X, (leftFamily₂ X).adjoint = leftFamily₂ X) :
    ∃ c : ℂ, ∀ X x, leftFamily₂ X (leftFamily₂ X x) = c • leftFamily₁ X x := by
  obtain ⟨a, ha⟩ := hilbertSchmidt_of_minimal_support partitionFunction traceFolds cylinders hp hf hs
  subst leftFamily₂
  have hd : bordisms.dagger partitionFunction a = a := by
    apply regularL_injective partitionFunction traceFolds cylinders
    funext X
    unfold regularL
    rw [← compose_adjoint]
    exact hself X
  have hfix : leftFamily₁ A a = a := by
    apply regularL_injective partitionFunction traceFolds cylinders
    rw [multiplier_regularL_family partitionFunction traceFolds hp.1.mem]
    funext X
    exact ContinuousLinearMap.ext (hs.1 X)
  by_cases hn : compose partitionFunction traceFolds A A A a = 0
  · have hz : a = 0 := left_faithful partitionFunction traceFolds cylinders (by rw [hn, map_zero])
    exact ⟨0, fun X x => by simp [hz, regularL]⟩
  let d := ‖compose partitionFunction traceFolds A A A a‖
  let c : ℂ := (↑d : ℂ)⁻¹
  have hd0 : d ≠ 0 := norm_ne_zero_iff.mpr hn
  have hc : c ≠ 0 := inv_ne_zero (by exact_mod_cast hd0)
  have hd' : bordisms.dagger partitionFunction (c • a) = c • a := by simp [c, map_smulₛₗ, hd]
  have hfix' : leftFamily₁ A (c • a) = c • a := by rw [map_smul, hfix]
  have hn' : ‖compose partitionFunction traceFolds A A A (c • a)‖ = 1 := by
    rw [map_smul, norm_smul]
    change ‖(↑d : ℂ)⁻¹‖ * d = 1
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hd0]
  have hreg : regularL partitionFunction traceFolds (c • a) = c • regularL partitionFunction traceFolds a := by
    funext X
    simp only [regularL, map_smul, Pi.smul_apply]
  have hh := minimal_square_normalized partitionFunction traceFolds hp _ hd' hfix' hn'
    (by rw [hreg]; exact hs.smul c)
  refine ⟨(c*c)⁻¹, fun X x => ?_⟩
  have hw := hh X x
  rw [hreg] at hw
  simp only [Pi.smul_apply, smul_apply, map_smul, smul_smul] at hw
  rw [← hw, inv_smul_smul₀ (mul_ne_zero hc hc)]

include cylinders in
theorem minimal_corner_scalar (hp : MinimalProjector partitionFunction traceFolds leftFamily₁)
    (hf : InBicommutant partitionFunction traceFolds leftFamily₂)
    (hs : Supported leftFamily₁ leftFamily₂) : ∃ c : ℂ, leftFamily₂ = c • leftFamily₁ :=
  scalar_of_square_scalar partitionFunction traceFolds hp.1 (fun _ => minimal_square_scalar partitionFunction
    traceFolds cylinders hp) leftFamily₂ hf hs

end Wormholes.TracePairingData
