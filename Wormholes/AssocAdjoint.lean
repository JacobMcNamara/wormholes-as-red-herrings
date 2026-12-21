module

public import Wormholes.ReconstructionStatements

/-!
# Adjoint formulas for positive collared structural maps

The supplied associativity and left-unit laws determine the action of their
daggers. The proof tests pure tensors and uses self-adjointness of the
positive cylinder operators; no uncollared identity map is assumed.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace Realization

variable {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction)

private theorem inner_cylinder_right (A : Obj) (t : ℝ) (ht : 0 < t)
    (x y : 𝒵.evolution.stateSpace A) :
    inner ℂ x (𝒵.evolution.op (cylinders.cyl A t) y) = inner ℂ (𝒵.evolution.op (cylinders.cyl A t) x) y := by
  rw [← (𝒵.evolution.op (cylinders.cyl A t)).adjoint_inner_left, ← 𝒵.evolution.adjoint, cylinders.self A t ht]

/-- The dagger of the positive collared associator reassociates in the
opposite direction and evolves each of the three tensor factors. -/
theorem assoc_dagger (A B C : Obj) (t : ℝ) (ht : 0 < t)
    (x : 𝒵.evolution.stateSpace A) (y : 𝒵.evolution.stateSpace B) (z : 𝒵.evolution.stateSpace C) :
    𝒵.evolution.op (bordisms.dag (identities.collars.assoc A B C t))
        (𝒵.gradedTensor.pure A _ x (𝒵.gradedTensor.pure B C y z)) =
      𝒵.gradedTensor.pure _ C
        (𝒵.gradedTensor.pure A B (𝒵.evolution.op (cylinders.cyl A t) x) (𝒵.evolution.op (cylinders.cyl B t) y))
        (𝒵.evolution.op (cylinders.cyl C t) z) := by
  let L := innerSL ℂ (𝒵.evolution.op (bordisms.dag (identities.collars.assoc A B C t))
    (𝒵.gradedTensor.pure A _ x (𝒵.gradedTensor.pure B C y z)))
  let T := innerSL ℂ (𝒵.gradedTensor.pure _ C
    (𝒵.gradedTensor.pure A B (𝒵.evolution.op (cylinders.cyl A t) x) (𝒵.evolution.op (cylinders.cyl B t) y))
    (𝒵.evolution.op (cylinders.cyl C t) z))
  have hmap : L = T := by
    apply 𝒵.gradedTensor.toFactorization.ext_on_pure
    intro ab c
    have hinner : L.comp ((𝒵.gradedTensor.pure _ C).flip c) =
        T.comp ((𝒵.gradedTensor.pure _ C).flip c) := by
      apply 𝒵.gradedTensor.toFactorization.ext_on_pure
      intro a b
      change inner ℂ (𝒵.evolution.op (bordisms.dag (identities.collars.assoc A B C t))
          (𝒵.gradedTensor.pure A _ x (𝒵.gradedTensor.pure B C y z)))
          (𝒵.gradedTensor.pure _ C (𝒵.gradedTensor.pure A B a b) c) =
        inner ℂ (𝒵.gradedTensor.pure _ C
          (𝒵.gradedTensor.pure A B (𝒵.evolution.op (cylinders.cyl A t) x) (𝒵.evolution.op (cylinders.cyl B t) y))
          (𝒵.evolution.op (cylinders.cyl C t) z)) (𝒵.gradedTensor.pure _ C (𝒵.gradedTensor.pure A B a b) c)
      rw [𝒵.evolution.adjoint, ContinuousLinearMap.adjoint_inner_left,
        𝒵.associativity A B C t ht]
      simp only [𝒵.gradedTensor.pure_inner]
      rw [𝒵.inner_cylinder_right A t ht, 𝒵.inner_cylinder_right B t ht,
        𝒵.inner_cylinder_right C t ht]
      exact (mul_assoc _ _ _).symm
    exact DFunLike.congr_fun hinner ab
  apply ext_inner_right ℂ
  intro w
  exact DFunLike.congr_fun hmap w

/-- Removing the left tensor factor 1 ∈ ℂ by the dagger of the positive
collared unitor gives the corresponding cylinder evolution. -/
theorem unL_dagger (A : Obj) (t : ℝ) (ht : 0 < t) (x : 𝒵.evolution.stateSpace A) :
    𝒵.evolution.op (bordisms.dag (identities.collars.reversals.unL A t))
      (𝒵.gradedTensor.pure _ _ 𝒵.evolution.one x) =
      𝒵.evolution.op (cylinders.cyl A t) x := by
  apply ext_inner_right ℂ
  intro y
  rw [𝒵.evolution.adjoint, ContinuousLinearMap.adjoint_inner_left, 𝒵.unit.left A t ht,
    𝒵.gradedTensor.pure_inner, inner_self_eq_norm_sq_to_K, 𝒵.evolution.norm_one]
  simpa using 𝒵.inner_cylinder_right A t ht x y

end Realization
end Wormholes.TracePairingData
