module

public import Mathlib

/-!
# Compact pointwise orbit closures from commuting compact operators

A family of linear isometries commuting with compact operators has relatively
compact orbits if the ranges of those operators approximate every vector. This
applies in particular to a compact operator with dense range, or a net of
compact operators converging strongly to the identity. Tychonoff's theorem then
gives compactness in the pointwise topology for arbitrary dependent products
of such orbit closures.

These are analytic prerequisites for compactness of a QFT's symmetry group.
They do not construct a QFT, identify its maximal symmetry group, or prove that
all compatibility conditions defining that group are closed.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Wormholes

variable {SymmetryIndex J H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Orbits are totally bounded when commuting compact operators have jointly
dense ranges. No topology or algebraic structure on the index set `SymmetryIndex` is
required; in applications its operators are a unitary group representation. -/
theorem totallyBounded_orbit_of_compact_approximation
    (U : SymmetryIndex → H →ₗᵢ[ℂ] H) (K : J → H →L[ℂ] H)
    (hcompact : ∀ j, IsCompactOperator (K j))
    (hcommute : ∀ j g x, U g (K j x) = K j (U g x))
    (happrox : ∀ x : H, ∀ ε > 0, ∃ j y, dist (K j y) x < ε)
    (x : H) : TotallyBounded (Set.range fun g => U g x) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨j, y, hnear⟩ := happrox x (ε / 2) (half_pos hε)
  have hK : TotallyBounded (Set.range fun g => K j (U g y)) := by
    apply ((hcompact j).isCompact_closure_image_closedBall ‖y‖).totallyBounded.subset
    rintro _ ⟨g, rfl⟩
    apply subset_closure
    refine ⟨U g y, ?_, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, (U g).norm_map]
    exact le_rfl
  obtain ⟨s, hs, hcover⟩ := Metric.totallyBounded_iff.mp hK (ε / 2) (half_pos hε)
  refine ⟨s, hs, ?_⟩
  rintro _ ⟨g, rfl⟩
  have hpoint := hcover (Set.mem_range_self g)
  simp only [Set.mem_iUnion, Metric.mem_ball] at hpoint ⊢
  obtain ⟨z, hz, hdist⟩ := hpoint
  refine ⟨z, hz, ?_⟩
  have huniform : dist (U g x) (K j (U g y)) < ε / 2 := by
    rw [← hcommute j g y, (U g).dist_map, dist_comm]
    exact hnear
  exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)

/-- On a complete normed space, the orbit closures in the preceding theorem
are compact. -/
theorem isCompact_closure_orbit_of_compact_approximation [CompleteSpace H]
    (U : SymmetryIndex → H →ₗᵢ[ℂ] H) (K : J → H →L[ℂ] H)
    (hcompact : ∀ j, IsCompactOperator (K j))
    (hcommute : ∀ j g x, U g (K j x) = K j (U g x))
    (happrox : ∀ x : H, ∀ ε > 0, ∃ j y, dist (K j y) x < ε)
    (x : H) : IsCompact (closure (Set.range fun g => U g x)) :=
  TotallyBounded.isCompact_of_isClosed
    (totallyBounded_orbit_of_compact_approximation U K hcompact hcommute happrox x).closure
    isClosed_closure

/-- A single commuting compact operator with dense range suffices. -/
theorem isCompact_closure_orbit_of_compact_denseRange [CompleteSpace H]
    (U : SymmetryIndex → H →ₗᵢ[ℂ] H) (T : H →L[ℂ] H)
    (hcompact : IsCompactOperator T) (hdense : DenseRange T)
    (hcommute : ∀ g x, U g (T x) = T (U g x))
    (x : H) : IsCompact (closure (Set.range fun g => U g x)) := by
  apply isCompact_closure_orbit_of_compact_approximation U (fun _ : Unit => T)
    (fun _ => hcompact) (fun _ => hcommute)
  intro z ε hε
  obtain ⟨y, hy⟩ := hdense.exists_dist_lt z hε
  exact ⟨(), y, by simpa only [dist_comm] using hy⟩

/-- Strong convergence of commuting compact operators to the identity gives
compact orbit closures. The indexing filter can be any nontrivial filter. -/
theorem isCompact_closure_orbit_of_strong_compact_approximation [CompleteSpace H]
    (U : SymmetryIndex → H →ₗᵢ[ℂ] H) (K : J → H →L[ℂ] H)
    (l : Filter J) [l.NeBot]
    (hcompact : ∀ j, IsCompactOperator (K j))
    (hcommute : ∀ j g x, U g (K j x) = K j (U g x))
    (hstrong : ∀ x : H, Tendsto (fun j => K j x) l (𝓝 x))
    (x : H) : IsCompact (closure (Set.range fun g => U g x)) := by
  apply isCompact_closure_orbit_of_compact_approximation U K hcompact hcommute
  intro y ε hε
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp (hstrong y) ε hε).exists
  exact ⟨j, y, hj⟩

/-- An arbitrary dependent product of compact orbit closures is compact.
For all spatial slices at once, the coordinate index can be a dependent pair
`Σ B, H B`; for operators and their inverses it can include a Boolean tag. -/
theorem isCompact_pointwiseOrbitProduct
    {A : Type*} {E : A → Type*} [∀ a, TopologicalSpace (E a)]
    (f : SymmetryIndex → ∀ a, E a)
    (hcompact : ∀ a, IsCompact (closure (Set.range fun g => f g a))) :
    IsCompact (Set.pi Set.univ fun a => closure (Set.range fun g => f g a)) :=
  isCompact_univ_pi hcompact

/-- In Hausdorff coordinate spaces, pointwise relative compactness implies
compactness of the closure of the entire family in the product topology. -/
theorem isCompact_pointwiseClosure
    {A : Type*} {E : A → Type*} [∀ a, TopologicalSpace (E a)] [∀ a, T2Space (E a)]
    (f : SymmetryIndex → ∀ a, E a)
    (hcompact : ∀ a, IsCompact (closure (Set.range fun g => f g a))) :
    IsCompact (closure (Set.range f)) := by
  apply Pi.isCompact_closure_iff.mpr
  intro a
  simpa only [← Set.range_comp, Function.comp_def] using hcompact a

/-- Pointwise coordinates for unitary operators and their inverses on all
spatial slices. `false` selects the operator and `true` its inverse. -/
def unitaryAndInverseValues
    {B : Type*} {E : B → Type*}
    [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℂ (E b)]
    (U : SymmetryIndex → ∀ b, E b ≃ₗᵢ[ℂ] E b)
    (g : SymmetryIndex) (a : Bool × (Σ b, E b)) : E a.2.1 :=
  if a.1 then (U g a.2.1).symm a.2.2 else U g a.2.1 a.2.2

/-- Compactness of the simultaneous pointwise closure of all unitary operators
and their inverses, on an arbitrary family of complete complex normed spaces.
No countability or finite-dimensionality condition is used. This is an ambient
compactness statement; compatibility conditions for a particular QFT still have
to be imposed and shown to define a closed subset. -/
theorem isCompact_unitaryAndInverse_pointwiseClosure
    {B : Type*} {E : B → Type*} {J : B → Type*}
    [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℂ (E b)]
    [∀ b, CompleteSpace (E b)]
    (U : SymmetryIndex → ∀ b, E b ≃ₗᵢ[ℂ] E b)
    (K : ∀ b, J b → E b →L[ℂ] E b)
    (hcompact : ∀ b j, IsCompactOperator (K b j))
    (hcommute : ∀ b j g x, U g b (K b j x) = K b j (U g b x))
    (happrox : ∀ b (x : E b), ∀ ε > 0, ∃ j y, dist (K b j y) x < ε) :
    IsCompact (closure (Set.range (unitaryAndInverseValues U))) := by
  apply isCompact_pointwiseClosure
  rintro ⟨tag, b, x⟩
  cases tag with
  | false =>
    exact isCompact_closure_orbit_of_compact_approximation
      (fun g => (U g b).toLinearIsometry) (K b) (hcompact b) (hcommute b) (happrox b) x
  | true =>
    apply isCompact_closure_orbit_of_compact_approximation
      (fun g => (U g b).symm.toLinearIsometry) (K b) (hcompact b) _ (happrox b) x
    intro j g y
    apply (U g b).injective
    simp only [LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply, hcommute b j g]

end Wormholes
