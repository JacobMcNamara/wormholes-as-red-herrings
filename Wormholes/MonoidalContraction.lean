module

public import Wormholes.ParityRecovery
public import Wormholes.MonoidalAdjoint

/-!
# A contractive monoidal natural transformation is unitary

Write T for the transformation between the QFTs M and N.
Preservation of 1 ∈ ℂ and naturality imply that T takes the
cylinder state of M to that of N. Contract and use (4.8) to obtain

    T_{Ā} 𝒯̂_A^M T_A† = 𝒯̂_A^N.

Since the two maps 𝒯̂ are antiunitary and each T_A is contractive,
T_A† preserves norms. Applying the argument to the adjoint gives
the other isometry.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData

universe h h'

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace Realization

variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
  (𝒵₂ : Realization.{h'} identities partitionFunction)
  (T : ∀ A, 𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₂.evolution.stateSpace A)
  (hunit : T spatial.empty 𝒵₁.evolution.one = 𝒵₂.evolution.one)
  (hnat : ∀ A B (f : bordisms.Hom A B) x, T B (𝒵₁.evolution.op f x) = 𝒵₂.evolution.op f (T A x))
  (htens : ∀ A B x y, T (disjointUnion.obj A B) (𝒵₁.gradedTensor.pure A B x y) =
    𝒵₂.gradedTensor.pure A B (T A x) (T B y))

include hunit hnat in
/-- Naturality and preservation of 1 ∈ ℂ identify the two thermofield doubles. -/
theorem monoidal_cylinderState (A : Obj) (s : ℝ) :
    T (disjointUnion.obj A (kets.bar A)) (kets.cylinderState 𝒵₁.evolution A s) =
      kets.cylinderState 𝒵₂.evolution A s := by
  simp only [KetBordisms.cylinderState, hnat, hunit]

include hunit hnat htens in
/-- Adjoint tensor compatibility gives the mixed identity for positive-cylinder
contractions, with no inverse or isometry assumption on the family. -/
theorem monoidal_contraction_duality (A : Obj) (s : ℝ) (x : 𝒵₂.evolution.stateSpace A) :
    T (kets.bar A) (kets.contraction 𝒵₁.evolution 𝒵₁.gradedTensor.toFactorization A s ((T A).adjoint x)) =
      kets.contraction 𝒵₂.evolution 𝒵₂.gradedTensor.toFactorization A s x := by
  apply ext_inner_left ℂ
  intro z
  calc
    _ = inner ℂ ((T (kets.bar A)).adjoint z)
        (kets.contraction 𝒵₁.evolution 𝒵₁.gradedTensor.toFactorization A s ((T A).adjoint x)) :=
      ((T (kets.bar A)).adjoint_inner_left _ z).symm
    _ = inner ℂ (𝒵₁.gradedTensor.pure A (kets.bar A) ((T A).adjoint x) ((T (kets.bar A)).adjoint z))
        (kets.cylinderState 𝒵₁.evolution A s) := kets.inner_contraction 𝒵₁.evolution
          𝒵₁.gradedTensor.toFactorization A s _ _
    _ = inner ℂ ((T (disjointUnion.obj A (kets.bar A))).adjoint (𝒵₂.gradedTensor.pure A (kets.bar A) x z))
        (kets.cylinderState 𝒵₁.evolution A s) := by
      rw [𝒵₁.monoidal_adjoint_tensor 𝒵₂ T htens]
    _ = inner ℂ (𝒵₂.gradedTensor.pure A (kets.bar A) x z)
        (T (disjointUnion.obj A (kets.bar A)) (kets.cylinderState 𝒵₁.evolution A s)) :=
      (T (disjointUnion.obj A (kets.bar A))).adjoint_inner_left _ _
    _ = inner ℂ (𝒵₂.gradedTensor.pure A (kets.bar A) x z) (kets.cylinderState 𝒵₂.evolution A s) := by
      rw [𝒵₁.monoidal_cylinderState 𝒵₂ T hunit hnat]
    _ = inner ℂ z (kets.contraction 𝒵₂.evolution 𝒵₂.gradedTensor.toFactorization A s x) :=
      (kets.inner_contraction 𝒵₂.evolution 𝒵₂.gradedTensor.toFactorization A s x z).symm

include hunit hnat htens in
/-- Letting the cylinder parameter tend to zero gives mixed duality for 𝒯̂. -/
theorem monoidal_duality (A : Obj) (x : 𝒵₂.evolution.stateSpace A) :
    T (kets.bar A) (𝒵₁.𝒯 A ((T A).adjoint x)) = 𝒵₂.𝒯 A x := by
  apply tendsto_nhds_unique
    ((T (kets.bar A)).continuous.continuousAt.tendsto.comp
      (kets.tendsto_contraction 𝒵₁.evolution 𝒵₁.gradedTensor.toFactorization 𝒵₁.snake A ((T A).adjoint x)))
  apply (kets.tendsto_contraction 𝒵₂.evolution 𝒵₂.gradedTensor.toFactorization 𝒵₂.snake A x).congr'
  exact Eventually.of_forall fun s =>
    (𝒵₁.monoidal_contraction_duality 𝒵₂ T hunit hnat htens A s x).symm

include hunit hnat htens in
/-- Mixed duality and contractivity give the lower norm bound for the adjoint. -/
theorem norm_le_adjoint_of_monoidal_contraction (hbound : ∀ A, ‖T A‖ ≤ 1)
    (A : Obj) (x : 𝒵₂.evolution.stateSpace A) : ‖x‖ ≤ ‖(T A).adjoint x‖ := by
  calc
    ‖x‖ = ‖𝒵₂.𝒯 A x‖ := ((𝒵₂.𝒯 A).norm_map x).symm
    _ = ‖T (kets.bar A) (𝒵₁.𝒯 A ((T A).adjoint x))‖ :=
      congrArg norm (𝒵₁.monoidal_duality 𝒵₂ T hunit hnat htens A x).symm
    _ ≤ ‖𝒵₁.𝒯 A ((T A).adjoint x)‖ := by
      simpa only [one_mul] using (T (kets.bar A)).le_of_opNorm_le (hbound (kets.bar A))
        (𝒵₁.𝒯 A ((T A).adjoint x))
    _ = ‖(T A).adjoint x‖ := (𝒵₁.𝒯 A).norm_map _

/-- A monoidal natural contraction fixing 1 ∈ ℂ is a unitary, even,
monoidal natural isomorphism. -/
theorem exists_iso_of_monoidal_contraction
    (hbound : ∀ A, ‖T A‖ ≤ 1)
    (hunit : T spatial.empty 𝒵₁.evolution.one = 𝒵₂.evolution.one)
    (hnat : ∀ A B (f : bordisms.Hom A B) x, T B (𝒵₁.evolution.op f x) = 𝒵₂.evolution.op f (T A x))
    (htens : ∀ A B x y, T (disjointUnion.obj A B) (𝒵₁.gradedTensor.pure A B x y) =
      𝒵₂.gradedTensor.pure A B (T A x) (T B y)) :
    ∃ e : 𝒵₁.toQFTWithCylinderIdentities.Iso 𝒵₂.toQFTWithCylinderIdentities, ∀ A x, e.app A x = T A x := by
  have hboundAdj (A : Obj) : ‖(T A).adjoint‖ ≤ 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using hbound A
  have hnormAdj (A : Obj) (x : 𝒵₂.evolution.stateSpace A) : ‖(T A).adjoint x‖ = ‖x‖ := by
    apply le_antisymm
    · simpa only [one_mul] using ((T A).adjoint).le_of_opNorm_le (hboundAdj A) x
    · exact 𝒵₁.norm_le_adjoint_of_monoidal_contraction 𝒵₂ T hunit hnat htens hbound A x
  have hnorm (A : Obj) (x : 𝒵₁.evolution.stateSpace A) : ‖T A x‖ = ‖x‖ := by
    apply le_antisymm
    · simpa only [one_mul] using (T A).le_of_opNorm_le (hbound A) x
    · have H := 𝒵₂.norm_le_adjoint_of_monoidal_contraction 𝒵₁ (fun A => (T A).adjoint)
        (𝒵₁.monoidal_adjoint_preservesUnit 𝒵₂ T hunit)
        (𝒵₁.monoidal_adjoint_natural 𝒵₂ T hnat)
        (𝒵₁.monoidal_adjoint_tensor 𝒵₂ T htens) hboundAdj A x
      simpa only [ContinuousLinearMap.adjoint_adjoint] using H
  have hsurj (A : Obj) : Function.Surjective (T A) := by
    have H := ((T A).adjoint).norm_map_iff_adjoint_comp_self.mp (hnormAdj A)
    rw [ContinuousLinearMap.adjoint_adjoint] at H
    intro y
    exact ⟨(T A).adjoint y, DFunLike.congr_fun H y⟩
  let e : ∀ A, 𝒵₁.evolution.stateSpace A ≃ₗᵢ[ℂ] 𝒵₂.evolution.stateSpace A := fun A =>
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := (T A).toLinearMap, norm_map' := hnorm A } (hsurj A)
  refine ⟨{
    app := e
    preservesUnit := hunit
    natural := hnat
    even := ?_
    tensor := htens }, fun _ _ => rfl⟩
  intro A x
  exact 𝒵₁.intertwiner_even 𝒵₂ A (T A) (hnat A A) x

theorem iso_of_monoidal_contraction
    (hbound : ∀ A, ‖T A‖ ≤ 1)
    (hunit : T spatial.empty 𝒵₁.evolution.one = 𝒵₂.evolution.one)
    (hnat : ∀ A B (f : bordisms.Hom A B) x, T B (𝒵₁.evolution.op f x) = 𝒵₂.evolution.op f (T A x))
    (htens : ∀ A B x y, T (disjointUnion.obj A B) (𝒵₁.gradedTensor.pure A B x y) =
      𝒵₂.gradedTensor.pure A B (T A x) (T B y)) :
    Nonempty (𝒵₁.toQFTWithCylinderIdentities.Iso 𝒵₂.toQFTWithCylinderIdentities) := by
  obtain ⟨e, _⟩ := 𝒵₁.exists_iso_of_monoidal_contraction 𝒵₂ T hbound hunit hnat htens
  exact ⟨e⟩

end Realization
end Wormholes.TracePairingData
