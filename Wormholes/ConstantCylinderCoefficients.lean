module

public import Wormholes.QFTComparison

/-!
# Matrix coefficients of bordisms and the case C_A(t) = f for all t > 0

The first identity applies to any bordism f ∶ A → B. For a constant
family of cylinders at A, (4.8) gives f̂ = id and (3.22) gives
f† = f and f ∘ f = f.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps kets}

namespace FunctorialQFT

variable (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction) (L : boundaryOps.GluingIdentities)
  (twistLaws : boundaryOps.TwistLaws)

/-- ⟨y ⊗ 𝒯̂_A x, |f⟩⟩ = ⟨y, f̂ x⟩ for every bordism f ∶ A → B. -/
theorem ketBordism_matrix_coeff {A B : Obj} (f : bordisms.Hom A B)
    (x : 𝒵.evolution.stateSpace A) (y : 𝒵.evolution.stateSpace B) :
    inner ℂ (𝒵.pure B (kets.bar A) y (𝒵.𝒯 L twistLaws A x))
        (𝒵.evolution.op (kets.ketBordism A B f) 𝒵.evolution.one) = inner ℂ y (𝒵.evolution.op f x) :=
  (((𝒵.toQFTWithBilinearTensorMap.toQFTWithSpinStatistics L.isomorphismsOnCylinders twistLaws).realization
    L.isomorphismsOnCylinders).presentation
    A B).matrix_coeff f x y |>.symm

/-- If f represents all the cylinders C_A(t) for t > 0, then f̂ acts as the identity by (4.8). -/
theorem constantCylinder_op_eq_self (A : Obj) (f : bordisms.Hom A A)
    (hc : ∀ r : ℝ, 0 < r → cylinders.cyl A r = f) (x : 𝒵.evolution.stateSpace A) : 𝒵.evolution.op f x = x := by
  apply tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ)) tendsto_const_nhds
  apply (𝒵.evolution.nondegenerate A x).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [hc r hr]

omit [CommMonoid Closed]

/-- The constant cylinder is automatically dagger self-adjoint. -/
theorem constantCylinder_dagger (A : Obj) (f : bordisms.Hom A A)
    (hc : ∀ r : ℝ, 0 < r → cylinders.cyl A r = f) : bordisms.dag f = f := by
  have h := cylinders.self A 1 one_pos
  rwa [hc 1 one_pos] at h

/-- Concatenation makes a constant cylinder idempotent. -/
theorem constantCylinder_idempotent (A : Obj) (f : bordisms.Hom A A)
    (hc : ∀ r : ℝ, 0 < r → cylinders.cyl A r = f) : bordisms.comp f f = f := by
  have h := cylinders.add A 1 1 one_pos one_pos
  rw [hc 1 one_pos, hc (1 + 1) (add_pos one_pos one_pos)] at h
  exact h.symm

end FunctorialQFT
end Wormholes.TracePairingData
