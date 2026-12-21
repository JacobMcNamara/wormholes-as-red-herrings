module

public import Mathlib

/-!
# The inclusion ℋ_B ⊆ ℋ̃_B^G in Theorem 1.1(c)

Every prepared state is fixed, by naturality and the trivial action
on ℋ̃_∅ ≃ ℂ. Their closed linear span lies in the closed subspace
of fixed vectors. The argument applies to any family of continuous
complex-linear operators fixing the preparations.

For the maximal unitary symmetry group G under which all sources
are neutral, the proof of `Realization.invariantStates` gives the
opposite inclusion as well as compactness of G.
-/

@[expose] public section

namespace Wormholes

variable {SymmetryIndex I H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Common fixed vectors of a family of bounded linear operators. In particular,
the family can be the operators of a unitary group representation. The definition
is the intersection of the kernels of `ρ g - id`. -/
def fixedSubspace (ρ : SymmetryIndex → H →L[ℂ] H) : Submodule ℂ H :=
  ⨅ g, (ρ g - ContinuousLinearMap.id ℂ H).ker

@[simp]
theorem mem_fixedSubspace_iff (ρ : SymmetryIndex → H →L[ℂ] H) (x : H) :
    x ∈ fixedSubspace ρ ↔ ∀ g, ρ g x = x := by
  simp [fixedSubspace, Submodule.mem_iInf, sub_eq_zero]

/-- The common fixed subspace is closed, since each operator is continuous. -/
theorem isClosed_fixedSubspace (ρ : SymmetryIndex → H →L[ℂ] H) :
    IsClosed (fixedSubspace ρ : Set H) := by
  simp only [fixedSubspace, Submodule.coe_iInf]
  exact isClosed_iInter fun g => (ρ g - ContinuousLinearMap.id ℂ H).isClosed_ker

/-- The closed linear span of the family v. For Theorem 1.1(c),
v consists of all |M⟩ = M̂(1) with ∂M = B. An element of the span
need not be the state prepared by any single manifold. -/
def preparedSubspace (v : I → H) : Submodule ℂ H :=
  (Submodule.span ℂ (Set.range v)).topologicalClosure

/-- The closed span of fixed vectors consists of fixed vectors.
The converse inclusion for the family of manifold states is the
substantive assertion in Theorem 1.1(c). -/
theorem preparedSubspace_le_fixedSubspace
    (ρ : SymmetryIndex → H →L[ℂ] H) (v : I → H)
    (hfixed : ∀ g i, ρ g (v i) = v i) :
    preparedSubspace v ≤ fixedSubspace ρ := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact (mem_fixedSubspace_iff ρ (v i)).mpr fun g => hfixed g i
  · exact isClosed_fixedSubspace ρ

/-- Naturality for a preparation map from the tensor-unit state space `ℂ`,
whose symmetry action is the identity, fixes the prepared state `p 1`. -/
theorem preparation_fixed_of_naturality
    (ρ : SymmetryIndex → H →L[ℂ] H) (p : ℂ →L[ℂ] H)
    (hnatural : ∀ g, (ρ g).comp p = p) (g : SymmetryIndex) :
    ρ g (p 1) = p 1 := by
  exact congrArg (fun f : ℂ →L[ℂ] H => f 1) (hnatural g)

/-- Naturality with a trivial action on the tensor unit implies the elementary
inclusion for the closed span of all preparation maps. -/
theorem preparedSubspace_le_fixedSubspace_of_naturality
    (ρ : SymmetryIndex → H →L[ℂ] H) (p : I → ℂ →L[ℂ] H)
    (hnatural : ∀ g i, (ρ g).comp (p i) = p i) :
    preparedSubspace (fun i => p i 1) ≤ fixedSubspace ρ := by
  apply preparedSubspace_le_fixedSubspace
  intro g i
  exact preparation_fixed_of_naturality ρ (p i) (fun g => hnatural g i) g

end Wormholes
