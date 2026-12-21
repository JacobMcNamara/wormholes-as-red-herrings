module

public import SuperHilbert.Grading
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension

/-!
# Unitary conjugacy of finite-dimensional involutions

The trace of each parity projection is the dimension of its eigenspace.
Equal ambient dimension and equal involution trace therefore give equal
even and odd dimensions. Isometries on the two orthogonal eigenspaces
assemble into an intertwining unitary.
-/

@[expose] public noncomputable section

namespace SuperHilbert

namespace Grading

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (grading₁ : Grading E)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- Matching isometries of the even and odd subspaces assemble into a
unitary intertwiner. -/
theorem exists_unitary_intertwiner (grading₂ : Grading F)
    (hd : Module.finrank ℂ E = Module.finrank ℂ F)
    (e : ∀ p : Bool, grading₁.subspace p ≃ₗᵢ[ℂ] grading₂.subspace p) :
    ∃ T : E ≃ₗᵢ[ℂ] F, ∀ x, grading₂.parity (T x) = T (grading₁.parity x) := by
  let c (p : Bool) : E →ₗ[ℂ] grading₁.subspace p :=
    LinearMap.codRestrict (grading₁.subspace p) (grading₁.component p).toLinearMap
      (grading₁.homogeneous_component p)
  let f (p : Bool) : E →ₗ[ℂ] F :=
    (grading₂.subspace p).subtype.comp ((e p).toLinearEquiv.toLinearMap.comp (c p))
  let t : E →ₗ[ℂ] F := f false + f true
  have hf (p : Bool) (x : E) : grading₂.Homogeneous p (f p x) :=
    (e p (c p x)).property
  have hfnorm (p : Bool) (x : E) : ‖f p x‖ = ‖grading₁.component p x‖ :=
    (e p).norm_map (c p x)
  have hnorm (x : E) : ‖t x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      ‖t x‖ ^ 2 = ‖f false x‖ ^ 2 + ‖f true x‖ ^ 2 := by
        simpa only [t, LinearMap.add_apply, pow_two] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
          (f false x) (f true x)
          (grading₂.inner_eq_zero_of_ne (hf false x) (hf true x) (by decide))
      _ = ‖grading₁.component false x‖ ^ 2 + ‖grading₁.component true x‖ ^ 2 := by
        rw [hfnorm, hfnorm]
      _ = ‖x‖ ^ 2 := (grading₁.norm_sq_components x).symm
  let t' : E →ₗᵢ[ℂ] F := { t with norm_map' := hnorm }
  refine ⟨t'.toLinearIsometryEquiv hd, ?_⟩
  intro x
  have hc (p : Bool) : c p (grading₁.parity x) = if p then -(c p x) else c p x := by
    apply Subtype.ext
    cases p <;> exact grading₁.component_parity _ x
  have hfp (p : Bool) : f p (grading₁.parity x) = if p then -(f p x) else f p x := by
    change ((e p (c p (grading₁.parity x)) : grading₂.subspace p) : F) = _
    rw [hc]
    cases p <;> simp [f]
  change grading₂.parity (f false x + f true x) = f false (grading₁.parity x) + f true (grading₁.parity x)
  rw [map_add, show grading₂.parity (f false x) = f false x from hf false x,
    show grading₂.parity (f true x) = -(f true x) from hf true x, hfp, hfp]
  rfl

end Grading

/-- Finite-dimensional complex unitary involutions of equal dimension and
equal trace are conjugate by a unitary between their underlying spaces. -/
theorem unitary_involution_conjugacy {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (U : E ≃ₗᵢ[ℂ] E) (V : F ≃ₗᵢ[ℂ] F)
    (hU : Function.Involutive U) (hV : Function.Involutive V)
    (hd : Module.finrank ℂ E = Module.finrank ℂ F)
    (ht : LinearMap.trace ℂ E U.toLinearEquiv.toLinearMap =
      LinearMap.trace ℂ F V.toLinearEquiv.toLinearMap) :
    ∃ T : E ≃ₗᵢ[ℂ] F, ∀ x, V (T x) = T (U x) := by
  let grading₁ : Grading E := ⟨U, hU⟩
  let grading₂ : Grading F := ⟨V, hV⟩
  have htrace (p : Bool) :
      LinearMap.trace ℂ E (grading₁.component p).toLinearMap =
        LinearMap.trace ℂ F (grading₂.component p).toLinearMap := by
    cases p
    · change LinearMap.trace ℂ E ((2 : ℂ)⁻¹ • (LinearMap.id + U.toLinearEquiv.toLinearMap)) =
        LinearMap.trace ℂ F ((2 : ℂ)⁻¹ • (LinearMap.id + V.toLinearEquiv.toLinearMap))
      rw [map_smul, map_smul, map_add, map_add, LinearMap.trace_id, LinearMap.trace_id, hd, ht]
    · change LinearMap.trace ℂ E ((2 : ℂ)⁻¹ • (LinearMap.id - U.toLinearEquiv.toLinearMap)) =
        LinearMap.trace ℂ F ((2 : ℂ)⁻¹ • (LinearMap.id - V.toLinearEquiv.toLinearMap))
      rw [map_smul, map_smul, map_sub, map_sub, LinearMap.trace_id, LinearMap.trace_id, hd, ht]
  have heqdim (p : Bool) : Module.finrank ℂ (grading₁.subspace p) = Module.finrank ℂ (grading₂.subspace p) := by
    have h := htrace p
    rw [(grading₁.component_isProj p).trace, (grading₂.component_isProj p).trace] at h
    exact_mod_cast h
  exact grading₁.exists_unitary_intertwiner grading₂ hd fun p =>
    (TauCeti.nonempty_linearIsometryEquiv_iff_finrank_eq.mpr (heqdim p)).some

end SuperHilbert
