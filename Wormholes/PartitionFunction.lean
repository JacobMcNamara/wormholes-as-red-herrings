module

public import Wormholes.PositiveKernel
public import Mathlib.Algebra.Star.MonoidHom

/-!
# The partition function ζ and the universal construction (§§4.1, 5.1)

Here `Closed` is the set of 𝓧-isomorphism classes of closed
𝓧-manifolds. Multiplication is disjoint union, the unit is ∅, and
`star` is conjugation. See SourceHigherAxioms for the version on
manifolds before passing to classes and SourceZetaDescent for the
proof that it defines this partition function.

The kernel at B is (4.3). Its space of finite formal sums is ℋ_B^pre
in (5.2)–(5.3). The separated completion in HilbertKernel.PositiveKernel
quotients by the null states and gives the universal Hilbert space ℋ_B.
The full Hilbert space ℋ̃_B of a QFT first enters in Definition 4.6.
Theorem 1.1(c) identifies ℋ_B with its G-invariant subspace.
-/

@[expose] public section

namespace Wormholes

universe u v w

/-- For each spatial manifold B, `Filling B` consists of bordisms
M : ∅ ⟶ B. Their overlap (4.2) is the closed manifold M₁† ∘ M₂.
`Bordisms.reflection` obtains these operations from the adjoint
and composition in the bordism category. -/
structure ReflectionData (Closed : Type u) [Star Closed] (Boundary : Type v) where
  Filling : Boundary → Type w
  overlap : {B : Boundary} → Filling B → Filling B → Closed
  overlap_star : ∀ {B : Boundary} (M N : Filling B),
    star (overlap M N) = overlap N M

variable {Closed : Type u} [CommMonoid Closed] [Star Closed]
  [TopologicalSpace Closed] {Boundary : Type v}

/-- Axioms 4.1–4.5 on isomorphism classes. The codomain ℂ expresses
finiteness. The star monoid homomorphism records reality,
multiplicativity and normalization. The two remaining fields give
continuity and reflection positivity. A finitely supported function
`c` collects the coefficients of repeated bordisms in (4.4).
The quadratic form is real by `overlap_star` and reality. -/
structure PartitionFunction (reflection : ReflectionData Closed Boundary) where
  ζ : Closed →⋆* ℂ
  continuous_ζ : Continuous ζ
  reflectionPositive : ∀ (B : Boundary) (c : reflection.Filling B →₀ ℂ),
    0 ≤ (c.sum fun M a => c.sum fun N b =>
      star a * b * ζ (reflection.overlap M N)).re

namespace PartitionFunction

variable {reflection : ReflectionData Closed Boundary} (partitionFunction : PartitionFunction reflection)

/-- The positive semidefinite kernel ⟨M₁|M₂⟩ = ζ(M₁† ∘ M₂).
This is defined for every B, including disconnected B. -/
def kernel (B : Boundary) : PositiveKernel (reflection.Filling B) where
  value M N := partitionFunction.ζ (reflection.overlap M N)
  hermitian M N := by
    rw [← map_star, reflection.overlap_star]
  nonneg := partitionFunction.reflectionPositive B

@[simp]
theorem kernel_value (B : Boundary) (M N : reflection.Filling B) :
    (partitionFunction.kernel B).value M N = partitionFunction.ζ (reflection.overlap M N) := rfl

end PartitionFunction
end Wormholes
