module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

/-!
# Equivariant embeddings from orthogonal intertwiners

For an orthogonal family of intertwiners `T j : V j → W` whose images
span densely, map `T j x` to `√((T j)† T j) x` in the corresponding
summand of any representation containing orthogonal copies of the
`V j`. The Gram identity gives a single equivariant isometry out of
`W` without choosing polar decompositions or summing operators.
-/

@[expose] public noncomputable section

open ContinuousLinearMap

namespace SuperHilbert

variable {G : Type*} [Group G] {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)} (T : V →L[ℂ] W)
  (hT : ∀ g x, T (ρ g x) = σ g (T x))

include hT in
theorem adjoint_intertwines (g : G) (y : W) :
    adjoint T (σ g y) = ρ g (adjoint T y) := by
  apply ext_inner_right ℂ
  intro x
  have h := hT g⁻¹ x
  rw [map_inv, map_inv] at h
  rw [adjoint_inner_left, LinearIsometryEquiv.inner_map_eq_flip,
    LinearIsometryEquiv.inner_map_eq_flip, adjoint_inner_left]
  exact congrArg (inner ℂ y) h.symm

/-- Positive square root of the Gram operator. -/
def gramRoot : V →L[ℂ] V := CFC.sqrt ((adjoint T).comp T)

include hT in
theorem gramRoot_intertwines (g : G) (x : V) :
    gramRoot T (ρ g x) = ρ g (gramRoot T x) := by
  let U := (ρ g).toLinearIsometry.toContinuousLinearMap
  have h : Commute ((adjoint T).comp T) U := by
    apply ContinuousLinearMap.ext
    intro y
    change adjoint T (T (ρ g y)) = ρ g (adjoint T (T y))
    rw [hT, adjoint_intertwines T hT]
  have he : Commute (gramRoot T) U := by
    rw [gramRoot, CFC.sqrt_eq_cfc]
    exact h.cfc_nnreal _
  exact congrArg (fun f : V →L[ℂ] V => f x) he.eq

theorem gramRoot_inner (x y : V) :
    inner ℂ (gramRoot T x) (gramRoot T y) = inner ℂ (T x) (T y) := by
  have hs : adjoint (gramRoot T) = gramRoot T := by
    rw [← star_eq_adjoint]
    exact (CFC.sqrt_nonneg _).star_eq
  have hp := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self T)
  have he : (adjoint (gramRoot T)).comp (gramRoot T) = (adjoint T).comp T := by
    rw [hs, ← ContinuousLinearMap.mul_def]
    exact CFC.sqrt_mul_sqrt_self _ hp
  rw [← adjoint_inner_right, ← adjoint_inner_right T]
  exact congrArg (fun f : V →L[ℂ] V => inner ℂ x (f y)) he

end

variable {J : Type*} {V : J → Type*} [∀ j, NormedAddCommGroup (V j)]
  [∀ j, InnerProductSpace ℂ (V j)] [∀ j, CompleteSpace (V j)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Realize `W` as a unitary subrepresentation of `H` from mutually
orthogonal copies of the sources of a total orthogonal family of maps. -/
theorem intertwiner_embedding (ρ : ∀ j, G →* (V j ≃ₗᵢ[ℂ] V j))
    (σ : G →* (W ≃ₗᵢ[ℂ] W)) (τ : G →* (H ≃ₗᵢ[ℂ] H))
    (T : ∀ j, V j →L[ℂ] W) (hT : ∀ j g x, T j (ρ j g x) = σ g (T j x))
    (ho : ∀ {j k}, j ≠ k → ∀ x y, inner ℂ (T j x) (T k y) = 0)
    (hd : (Submodule.span ℂ (Set.range fun p : Σ j, V j => T p.1 p.2)).topologicalClosure = ⊤)
    (u : ∀ j, V j →L[ℂ] H) (hu : ∀ j g x, u j (ρ j g x) = τ g (u j x))
    (hi : ∀ j x y, inner ℂ (u j x) (u j y) = inner ℂ x y)
    (hp : ∀ {j k}, j ≠ k → ∀ x y, inner ℂ (u j x) (u k y) = 0) :
    ∃ E : W →ₗᵢ[ℂ] H, ∀ g y, E (σ g y) = τ g (E y) := by
  let v (p : Σ j, V j) := T p.1 p.2
  let w (p : Σ j, V j) := u p.1 (gramRoot (T p.1) p.2)
  have gram (p q) : inner ℂ (v p) (v q) = inner ℂ (w p) (w q) := by
    obtain ⟨j,x⟩ := p
    obtain ⟨k,y⟩ := q
    dsimp only [v, w]
    by_cases h : j = k
    · subst k
      rw [hi, gramRoot_inner]
    · rw [ho h, hp h]
  let E := TauCeti.linearIsometryOfInnerEq hd gram
  have he (j x) : E (T j x) = u j (gramRoot (T j) x) :=
    TauCeti.linearIsometryOfInnerEq_apply hd gram ⟨j,x⟩
  refine ⟨E, fun g => ?_⟩
  have eq : E.toContinuousLinearMap.comp (σ g).toLinearIsometry.toContinuousLinearMap =
      (τ g).toLinearIsometry.toContinuousLinearMap.comp E.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr hd)
    rintro _ ⟨⟨j,x⟩, rfl⟩
    change E (σ g (T j x)) = τ g (E (T j x))
    rw [← hT, he, he, gramRoot_intertwines _ (hT j), hu]
  exact fun y => congrArg (fun f : W →L[ℂ] H => f y) eq

end SuperHilbert
