module

public import Wormholes.TensoratorSpace

/-!
# Finite linear and quadratic forms in tensorator entries

Finite lists of terms define finitely supported coefficient families. Repeated
entries combine automatically, and evaluating the resulting form recovers the
original finite sum.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {traceFolds : bordisms.TraceFolds} {partitionFunction : PartitionFunction reflection}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup)

namespace SectorRepresentatives

variable {disjointUnion : bordisms.TensorData} (partialComposition : disjointUnion.PartialComposition)
  (hL : partialComposition.Gluing)

/-- The coefficient family of a finite list of linear terms. -/
def linearTerms {I : Type*} [Fintype I] (a : I → ℂ)
    (x : I → sectors.TensoratorEntryIndex cylinders partialComposition hL) : sectors.TensoratorEntryIndex
      cylinders partialComposition hL →₀ ℂ :=
  ∑ i, Finsupp.single (x i) (a i)

/-- The coefficient family of a finite list of quadratic terms. -/
def quadraticTerms {I : Type*} [Fintype I] (a : I → ℂ)
    (x : I → sectors.TensoratorEntryIndex cylinders partialComposition hL × sectors.TensoratorEntryIndex
      cylinders partialComposition hL) :
    sectors.TensoratorEntryIndex cylinders partialComposition hL × sectors.TensoratorEntryIndex cylinders
      partialComposition hL →₀ ℂ :=
  ∑ i, Finsupp.single (x i) (a i)

/-- Evaluation of linear coefficients is a complex-linear map. -/
def linearEvaluation (tensorators : sectors.Tensorators cylinders partialComposition hL) :
    (sectors.TensoratorEntryIndex cylinders partialComposition hL →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun c => c.eval tensorators)

/-- Evaluation of quadratic coefficients is a complex-linear map. -/
def quadraticEvaluation (tensorators : sectors.Tensorators cylinders partialComposition hL) :
    (sectors.TensoratorEntryIndex cylinders partialComposition hL × sectors.TensoratorEntryIndex cylinders
      partialComposition hL →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun c => c.1.eval tensorators * c.2.eval tensorators)

theorem linearEvaluation_apply (tensorators : sectors.Tensorators cylinders partialComposition hL)
    (a : sectors.TensoratorEntryIndex cylinders partialComposition hL →₀ ℂ) :
    sectors.linearEvaluation cylinders partialComposition hL tensorators a = a.sum (fun c z =>
      z * c.eval tensorators) := by
  simp only [linearEvaluation, Finsupp.linearCombination_apply, smul_eq_mul]

theorem quadraticEvaluation_apply (tensorators : sectors.Tensorators cylinders partialComposition hL)
    (a : sectors.TensoratorEntryIndex cylinders partialComposition hL × sectors.TensoratorEntryIndex cylinders
      partialComposition hL →₀ ℂ) :
    sectors.quadraticEvaluation cylinders partialComposition hL tensorators a =
      a.sum (fun c z => z * c.1.eval tensorators * c.2.eval tensorators) := by
  simp only [quadraticEvaluation, Finsupp.linearCombination_apply, smul_eq_mul, mul_assoc]

/-- Evaluation preserves the finite list, even when some entries repeat. -/
theorem linearTerms_eval {I : Type*} [Fintype I] (a : I → ℂ)
    (x : I → sectors.TensoratorEntryIndex cylinders partialComposition hL) (tensorators :
      sectors.Tensorators cylinders partialComposition hL) :
    (sectors.linearTerms cylinders partialComposition hL a x).sum (fun c z => z * c.eval tensorators) =
      ∑ i, a i * (x i).eval tensorators := by
  rw [← linearEvaluation_apply]
  simp [linearTerms, linearEvaluation]

/-- Evaluation preserves the finite list of quadratic terms. -/
theorem quadraticTerms_eval {I : Type*} [Fintype I] (a : I → ℂ)
    (x : I → sectors.TensoratorEntryIndex cylinders partialComposition hL × sectors.TensoratorEntryIndex
      cylinders partialComposition hL) (tensorators : sectors.Tensorators cylinders partialComposition hL) :
    (sectors.quadraticTerms cylinders partialComposition hL a x).sum
        (fun c z => z * c.1.eval tensorators * c.2.eval tensorators) =
      ∑ i, a i * (x i).1.eval tensorators * (x i).2.eval tensorators := by
  rw [← quadraticEvaluation_apply]
  simp [quadraticTerms, quadraticEvaluation, mul_assoc]

/-- A matrix equation is evaluated by the two linear coefficient maps. -/
theorem MatrixEquation.value_eq_evaluations (q : sectors.MatrixEquation cylinders partialComposition hL)
    (tensorators : sectors.Tensorators cylinders partialComposition hL) :
    q.value tensorators = sectors.linearEvaluation cylinders partialComposition hL tensorators q.linear +
      sectors.quadraticEvaluation cylinders partialComposition hL tensorators q.quadratic := by
  rw [MatrixEquation.value, linearEvaluation_apply, quadraticEvaluation_apply]

end SectorRepresentatives
end Wormholes.TracePairingData
