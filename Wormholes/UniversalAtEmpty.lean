module

public import Wormholes.PartitionFunction
public import Wormholes.MinimalRealization

/-!
# The universal Hilbert space at ∅ (§5)

A compact Euclidean 𝓧-manifold with empty boundary is a closed
𝓧-manifold M. The gluing in the inner product is then M̄ ⊔ N.
By Axioms 4.2 and 4.3 the inner product factors as

    ⟨M | N⟩ = ζ(M)̄ ζ(N).

Consequently |M⟩ ↦ ζ(M) gives the unique unitary ℋ_∅ ≃ ℂ
carrying |∅⟩ to 1 with these values. More generally adjoining
a closed component M to a preparation multiplies its ket by ζ(M).
-/

@[expose] public noncomputable section

namespace Wormholes

namespace PositiveKernel

variable {I : Type*} (K : PositiveKernel I)

/-- A vector in the universal Hilbert space is determined by its overlaps
with all preparation vectors, since their linear span is dense. -/
theorem ext_of_inner_ket {x y : K.Hilbert}
    (h : ∀ i, inner ℂ (K.ket i) x = inner ℂ (K.ket i) y) : x = y := by
  have heq : innerSLFlip ℂ x = innerSLFlip ℂ y := by
    apply ContinuousLinearMap.ext_on K.dense_span_ket
    rintro _ ⟨i, rfl⟩
    exact h i
  apply ext_inner_left ℂ
  intro v
  exact congrArg (fun f : K.Hilbert →L⋆[ℂ] ℂ => f v) heq

end PositiveKernel

namespace PartitionFunction

universe u v w

variable {Closed : Type u} [CommMonoid Closed] [Star Closed]
  [TopologicalSpace Closed] {Boundary : Type v}
  {reflection : ReflectionData.{u, v, w} Closed Boundary} (partitionFunction : PartitionFunction reflection)

/-- Factorization identifies the space at ∅ with `ℂ`. The uniqueness here
fixes the image of every named filling state; it is not uniqueness of QFTs. -/
theorem existsUnique_emptyEquiv
    (emptyBoundary : Boundary) (e : reflection.Filling emptyBoundary ≃ Closed)
    (hoverlap : ∀ i j : reflection.Filling emptyBoundary,
      reflection.overlap i j = star (e i) * e j) :
    ∃! U : (partitionFunction.kernel emptyBoundary).Hilbert ≃ₗᵢ[ℂ] ℂ,
      ∀ i, U ((partitionFunction.kernel emptyBoundary).ket i) = partitionFunction.ζ (e i) := by
  have hone : (1 : ℂ) ∈ Submodule.span ℂ
      (Set.range (fun i : reflection.Filling emptyBoundary => partitionFunction.ζ (e i))) := by
    apply Submodule.subset_span
    exact ⟨e.symm 1, by simp⟩
  have hspan : (Submodule.span ℂ
      (Set.range (fun i : reflection.Filling emptyBoundary => partitionFunction.ζ (e i)))).topologicalClosure
      = ⊤ := by
    have htop : Submodule.span ℂ
        (Set.range (fun i : reflection.Filling emptyBoundary => partitionFunction.ζ (e i))) = ⊤ := by
      apply Submodule.eq_top_iff'.mpr
      intro z
      simpa using Submodule.smul_mem _ z hone
    simp [htop]
  apply existsUnique_minimalRealizationEquiv
    (partitionFunction.kernel emptyBoundary).ket (fun i => partitionFunction.ζ (e i))
    (partitionFunction.kernel emptyBoundary).closure_span_ket hspan
  intro i j
  rw [(partitionFunction.kernel emptyBoundary).inner_ket]
  simp [kernel_value, hoverlap, map_star, RCLike.inner_apply, RCLike.star_def, mul_comm]

/-- The identification at ∅ whose existence and uniqueness follow from
partition-function multiplicativity and the empty-boundary gluing law. -/
def emptyEquiv
    (emptyBoundary : Boundary) (e : reflection.Filling emptyBoundary ≃ Closed)
    (hoverlap : ∀ i j : reflection.Filling emptyBoundary,
      reflection.overlap i j = star (e i) * e j) :
    (partitionFunction.kernel emptyBoundary).Hilbert ≃ₗᵢ[ℂ] ℂ :=
  Classical.choose (partitionFunction.existsUnique_emptyEquiv emptyBoundary e hoverlap)

@[simp]
theorem emptyEquiv_ket
    (emptyBoundary : Boundary) (e : reflection.Filling emptyBoundary ≃ Closed)
    (hoverlap : ∀ i j : reflection.Filling emptyBoundary,
      reflection.overlap i j = star (e i) * e j) (i : reflection.Filling emptyBoundary) :
    partitionFunction.emptyEquiv emptyBoundary e hoverlap ((partitionFunction.kernel emptyBoundary).ket i) =
      partitionFunction.ζ (e i) :=
  (Classical.choose_spec (partitionFunction.existsUnique_emptyEquiv emptyBoundary e hoverlap)).1 i

/-- Every unitary with the specified images of kets of closed manifolds is the
identification at ∅. -/
theorem emptyEquiv_unique
    (emptyBoundary : Boundary) (e : reflection.Filling emptyBoundary ≃ Closed)
    (hoverlap : ∀ i j : reflection.Filling emptyBoundary,
      reflection.overlap i j = star (e i) * e j)
    (U : (partitionFunction.kernel emptyBoundary).Hilbert ≃ₗᵢ[ℂ] ℂ)
    (hU : ∀ i, U ((partitionFunction.kernel emptyBoundary).ket i) = partitionFunction.ζ (e i)) :
    U = partitionFunction.emptyEquiv emptyBoundary e hoverlap :=
  (Classical.choose_spec (partitionFunction.existsUnique_emptyEquiv emptyBoundary e hoverlap)).2 U hU

/-- A closed component acts on a prepared state by its scalar partition
function, provided the specified overlap equation holds against every filling.
No density of states in an external QFT is assumed. -/
theorem ket_spectator
    (B : Boundary) (M N : reflection.Filling B) (closed : Closed)
    (hoverlap : ∀ P : reflection.Filling B,
      reflection.overlap P N = reflection.overlap P M * closed) :
    (partitionFunction.kernel B).ket N = partitionFunction.ζ closed • (partitionFunction.kernel B).ket M := by
  apply (partitionFunction.kernel B).ext_of_inner_ket
  intro P
  rw [inner_smul_right, (partitionFunction.kernel B).inner_ket, (partitionFunction.kernel B).inner_ket]
  simp [kernel_value, hoverlap, mul_comm]

end PartitionFunction
end Wormholes
