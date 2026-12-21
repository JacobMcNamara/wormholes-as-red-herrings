module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth maps into finite-dimensional real algebras

Test all linear coordinates to work without a distinguished algebra norm.
In any finite-dimensional normed space this test is equivalent to ordinary
manifold smoothness. It is also equivalent to ordinary smoothness after
any linear choice of finite-dimensional coordinates.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open scoped Manifold ContDiff

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M] {s : Set M}

variable {A B C : Type*} [AddCommGroup A] [Module ℝ A]
  [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
  {u : M → A} {v : M → B}

def ScalarSmoothOn (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) (u : M → A) (s : Set M) : Prop :=
  ∀ ℓ : A →ₗ[ℝ] ℝ, ContMDiffOn smoothModel 𝓘(ℝ, ℝ) ∞ (fun x => ℓ (u x)) s

theorem ScalarSmoothOn.linear (hu : ScalarSmoothOn smoothModel u s) (f : A →ₗ[ℝ] B) :
    ScalarSmoothOn smoothModel (fun x => f (u x)) s :=
  fun ℓ => hu (ℓ.comp f)

theorem ScalarSmoothOn.congr (hu : ScalarSmoothOn smoothModel u s) {w : M → A} (hw : Set.EqOn w u s) :
    ScalarSmoothOn smoothModel w s :=
  fun ℓ => (hu ℓ).congr fun _ hx => congrArg ℓ (hw hx)

theorem ScalarSmoothOn.mono (hu : ScalarSmoothOn smoothModel u s) {t : Set M} (ht : t ⊆ s) :
    ScalarSmoothOn smoothModel u t := fun ℓ => (hu ℓ).mono ht

theorem scalarSmoothOn_const (a : A) : ScalarSmoothOn smoothModel (fun _ : M => a) s :=
  fun _ => contMDiffOn_const

theorem ScalarSmoothOn.bilinear [FiniteDimensional ℝ A]
    (hu : ScalarSmoothOn smoothModel u s) (hv : ScalarSmoothOn smoothModel v s) (b : A →ₗ[ℝ] B →ₗ[ℝ] C) :
    ScalarSmoothOn smoothModel (fun x => b (u x) (v x)) s := by
  intro ℓ
  let e := Module.finBasis ℝ A
  have he : (fun x => ℓ (b (u x) (v x))) =
      fun x => ∑ k, e.coord k (u x) * ℓ (b (e k) (v x)) := by
    funext x
    have h := congrArg (fun a => ℓ (b a (v x))) (e.sum_repr (u x))
    simpa only [Module.Basis.coord_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
      using h.symm
  rw [he]
  exact contMDiffOn_finsetSum fun k _ =>
    (hu (e.coord k)).smul (hv (ℓ.comp (b (e k))))

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem scalarSmoothOn_iff (f : M → Y) :
    ScalarSmoothOn smoothModel f s ↔ ContMDiffOn smoothModel 𝓘(ℝ, Y) ∞ f s := by
  constructor
  · intro hf
    let e := Module.finBasis ℝ Y
    have h : f = fun x => ∑ k, e.coord k (f x) • e k :=
      funext fun x => (e.sum_repr (f x)).symm
    rw [h]
    exact contMDiffOn_finsetSum fun k _ => (hf (e.coord k)).smul contMDiffOn_const
  · intro hf ℓ
    exact ℓ.toContinuousLinearMap.contMDiff.comp_contMDiffOn hf

theorem scalarSmoothOn_coords (e : A ≃ₗ[ℝ] Y) (f : M → A) :
    ScalarSmoothOn smoothModel f s ↔ ContMDiffOn smoothModel 𝓘(ℝ, Y) ∞ (fun x => e (f x)) s := by
  rw [← scalarSmoothOn_iff]
  constructor
  · exact fun h => h.linear e.toLinearMap
  · intro h
    refine (h.linear e.symm.toLinearMap).congr ?_
    exact fun x _ => (e.symm_apply_apply (f x)).symm

end Wormholes.PinPlus
