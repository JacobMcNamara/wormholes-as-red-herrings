module

public import Wormholes.AntiunitaryConjugationChange

/-!
# The ket bordisms |C_A(t)⟩_Bord for t > 0 determine 𝒯̂_A
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms

universe u v r i a h h'

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

namespace ConjugationConvention
open Filter Topology

variable (conjugation₂ : ConjugationConvention boundaryGeometry) {partitionFunction :
  PartitionFunction bordisms.reflection}
    (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction) {A C : Obj}

/-- The coefficient formula uses an arbitrary test state on the conjugate boundary. -/
theorem coefficient (A : Obj) (t : ℝ) (ht' : 0 < t) (x : 𝒵.evolution.stateSpace A)
    (y : 𝒵.evolution.stateSpace (bordisms.bar A)) :
    inner ℂ y (conjugation₂.𝒯 𝒵 A (𝒵.evolution.op (cylinders.cyl A t) x)) =
      inner ℂ (𝒵.tensor A (bordisms.bar A) (HilbertTensor.pure x y))
        (𝒵.evolution.op (bordisms.ketBordism A A (cylinders.cyl A t)) 𝒵.evolution.one) := by
  let W := conjugation₂.diagrams.laws.toGluingIdentities.isomorphismsOnCylinders
  let M := (𝒵.toQFTWithBilinearTensorMap.toQFTWithSpinStatistics W boundaryGeometry.twistLaws).realization W
  let kets := cylinders.ketBordisms ht conjugation₁
  exact (congrArg (inner ℂ y) (kets.contraction_eq_antiunitary_cylinder M.evolution
    M.gradedTensor.toFactorization M.snake A ht' x).symm).trans
      (kets.inner_contraction M.evolution M.gradedTensor.toFactorization A t x y)

/-- It suffices to check the matrix coefficients for every t > 0,
even when the identity is not represented by a bordism. -/
theorem determined (A : Obj) (U : 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (bordisms.bar A))
    (hu : ∀ (t : ℝ), 0 < t → ∀ (x : 𝒵.evolution.stateSpace A) (y : 𝒵.evolution.stateSpace (bordisms.bar A)),
      inner ℂ y (U (𝒵.evolution.op (cylinders.cyl A t) x)) =
        inner ℂ (𝒵.tensor A (bordisms.bar A) (HilbertTensor.pure x y))
          (𝒵.evolution.op (bordisms.ketBordism A A (cylinders.cyl A t)) 𝒵.evolution.one)) :
    conjugation₂.𝒯 𝒵 A = U := by
  ext x
  apply tendsto_nhds_unique ((conjugation₂.𝒯 𝒵 A).continuous.continuousAt.tendsto.comp
    (𝒵.evolution.nondegenerate A x))
  apply (U.continuous.continuousAt.tendsto.comp (𝒵.evolution.nondegenerate A x)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  apply ext_inner_left ℂ
  intro y
  exact (hu t ht' x y).trans (conjugation₂.coefficient 𝒵 A t ht' x y).symm

end ConjugationConvention

end Wormholes.Bordisms
