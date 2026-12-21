module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Density of matrix coefficients

For a family of strongly continuous unitary representations on complex
inner product spaces, assume the coefficients separate group elements,
contain the constant one, and are closed under products and conjugates.
Their complex linear span is then uniformly dense on a compact group.
The representations need not be finite dimensional.
-/

@[expose] public noncomputable section

namespace SuperHilbert

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  (V : ι → Type*) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
  (ρ : ∀ i, G →* (V i ≃ₗᵢ[ℂ] V i))

/-- A separating family of unitary representations whose matrix
coefficients form a conjugation-stable multiplicative system. -/
structure CoefficientSystem : Prop where
  continuous : ∀ i x, Continuous (fun g => ρ i g x)
  separates : ∀ g h : G, g ≠ h → ∃ i, ∃ x y : V i,
    inner ℂ x (ρ i g y) ≠ inner ℂ x (ρ i h y)
  one : ∃ i, ∃ x y : V i, ∀ g, inner ℂ x (ρ i g y) = 1
  mul : ∀ i j (x y : V i) (z w : V j), ∃ k, ∃ a b : V k, ∀ g,
    inner ℂ a (ρ k g b) = inner ℂ x (ρ i g y) * inner ℂ z (ρ j g w)
  conj : ∀ i (x y : V i), ∃ j, ∃ a b : V j, ∀ g,
    inner ℂ a (ρ j g b) = star (inner ℂ x (ρ i g y))

namespace CoefficientSystem

open scoped Pointwise

def coefficients : Set C(G, ℂ) :=
  {f | ∃ i, ∃ x y : V i, ∀ g, f g = inner ℂ x (ρ i g y)}

variable {V ρ} (h : CoefficientSystem V ρ)

def coefficientMonoid : Submonoid C(G, ℂ) where
  carrier := coefficients V ρ
  one_mem' := by
    obtain ⟨i,x,y,hxy⟩ := h.one
    exact ⟨i,x,y,fun g => (hxy g).symm⟩
  mul_mem' := by
    rintro f g ⟨i,x,y,hxy⟩ ⟨j,z,w,hzw⟩
    obtain ⟨k,a,b,hab⟩ := h.mul i j x y z w
    exact ⟨k,a,b,fun t => by rw [ContinuousMap.mul_apply, hxy, hzw, hab]⟩

include h

theorem star_coefficients : star (coefficients V ρ) ⊆ coefficients V ρ := by
  apply Set.star_subset.mpr
  rintro f ⟨i,x,y,hxy⟩
  obtain ⟨j,a,b,hab⟩ := h.conj i x y
  exact Set.mem_star.mpr ⟨j,a,b,fun g => by rw [ContinuousMap.star_apply, hxy, hab]⟩

theorem adjoin_eq_span :
    (StarAlgebra.adjoin ℂ (coefficients V ρ)).toSubalgebra.toSubmodule =
      Submodule.span ℂ (coefficients V ρ) := by
  rw [StarAlgebra.adjoin_eq_span, Set.union_eq_self_of_subset_right h.star_coefficients]
  exact congrArg (fun S : Submonoid C(G, ℂ) => Submodule.span ℂ (S : Set C(G, ℂ)))
    (Submonoid.closure_eq h.coefficientMonoid)

theorem adjoin_separates : (StarAlgebra.adjoin ℂ (coefficients V ρ)).SeparatesPoints := by
  intro g k hne
  obtain ⟨i,x,y,hxy⟩ := h.separates g k hne
  let f : C(G, ℂ) := ⟨fun t => inner ℂ x (ρ i t y), continuous_const.inner (h.continuous i y)⟩
  have hf : f ∈ coefficients V ρ := ⟨i,x,y,fun _ => rfl⟩
  exact ⟨f, ⟨f, StarAlgebra.subset_adjoin ℂ _ hf, rfl⟩, hxy⟩

theorem span_dense [CompactSpace G] :
    (Submodule.span ℂ (coefficients V ρ)).topologicalClosure = ⊤ := by
  rw [← h.adjoin_eq_span]
  have hd := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    _ h.adjoin_separates
  exact congrArg (fun A : StarSubalgebra ℂ C(G, ℂ) => A.toSubalgebra.toSubmodule) hd

end CoefficientSystem
end SuperHilbert
