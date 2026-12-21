module

public import Wormholes.ConstantCylinderCoefficients
public import Wormholes.DimensionOneOfIdentityKet

/-!
# Detecting an odd line by the ordinary trace and the super-trace

Suppose C_A(t) = f for all t > 0. By (4.8) its operator is the
identity. If ζ(tr_Bord f) = 1 the cylinder state has norm one and
ℋ̃_A is one-dimensional. If also ζ(tr_Bord(θ_A ∘ f)) = −1, the
line is odd by spin–statistics.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.FunctorialQFT

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps kets}
  (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction) (L : boundaryOps.GluingIdentities) (twistLaws :
    boundaryOps.TwistLaws)

include L twistLaws

/-- A unit vector of odd parity spans ℋ̃_A. -/
theorem oddLine_of_constantCylinder (A : Obj) (f : bordisms.Hom A A)
    (hc : ∀ r : ℝ, 0 < r → cylinders.cyl A r = f)
    (htrace : partitionFunction.ζ (bordisms.bordismTrace f) = 1)
    (htwist : partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post (boundaryOps.twist A) f)) = -1) :
    ∃ x : 𝒵.evolution.stateSpace A, ‖x‖ = 1 ∧ (∀ y : 𝒵.evolution.stateSpace A, ∃ c : ℂ, y = c • x) ∧
      (𝒵.grade A).parity x = -x := by
  have hf := constantCylinder_dagger A f hc
  have hi := constantCylinder_idempotent A f hc
  let z := 𝒵.evolution.op (kets.ketBordism A A f) 𝒵.evolution.one
  have hzinner : inner ℂ z z = 1 := by
    change inner ℂ (𝒵.evolution.op (kets.ketBordism A A f) 𝒵.evolution.one)
      (𝒵.evolution.op (kets.ketBordism A A f) 𝒵.evolution.one) = 1
    rw [kets.inner_ketBordism 𝒵.evolution, TracePairingData.tracePairing, hf, hi, htrace]
  have hz : ‖z‖ = 1 := by
    have hsq := norm_sq_eq_re_inner (𝕜 := ℂ) z
    rw [hzinner] at hsq
    change ‖z‖ ^ 2 = 1 at hsq
    nlinarith [norm_nonneg z]
  have hcoeff (x y : 𝒵.evolution.stateSpace A) :
      inner ℂ (𝒵.pure A (kets.bar A) y (𝒵.𝒯 L twistLaws A x)) z = inner ℂ y x := by
    rw [𝒵.ketBordism_matrix_coeff L twistLaws f x y, 𝒵.constantCylinder_op_eq_self A f hc x]
  obtain ⟨x, hx, hspan, hket⟩ := exists_unit_vector_of_identity_ket
    (𝒵.pure A (kets.bar A))
    (𝒵.gradedFactorization.toFactorization.pure_inner A (kets.bar A))
    (𝒵.gradedFactorization.toFactorization.pure_dense A (kets.bar A))
    (𝒵.𝒯 L twistLaws A) z hz hcoeff
  have htw : inner ℂ z (𝒵.evolution.op (kets.ketBordism A A (boundaryOps.post (boundaryOps.twist A) f))
    𝒵.evolution.one) = -1 := by
    change inner ℂ (𝒵.evolution.op (kets.ketBordism A A f) 𝒵.evolution.one)
      (𝒵.evolution.op (kets.ketBordism A A (boundaryOps.post (boundaryOps.twist A) f)) 𝒵.evolution.one) = -1
    rw [kets.inner_ketBordism 𝒵.evolution, TracePairingData.tracePairing, hf, ← twistLaws.natural A A A f f,
      hi, htwist]
  have hpar : inner ℂ x ((𝒵.grade A).parity x) = -1 := by
    calc
      inner ℂ x ((𝒵.grade A).parity x) =
          inner ℂ x (𝒵.evolution.op (boundaryOps.post (boundaryOps.twist A) f) x) := by
        rw [𝒵.post, 𝒵.constantCylinder_op_eq_self A f hc, 𝒵.spin_statistics L twistLaws]
      _ = inner ℂ (𝒵.pure A (kets.bar A) x (𝒵.𝒯 L twistLaws A x))
          (𝒵.evolution.op (kets.ketBordism A A (boundaryOps.post (boundaryOps.twist A) f)) 𝒵.evolution.one) :=
        (𝒵.ketBordism_matrix_coeff L twistLaws _ x x).symm
      _ = -1 := by rw [hket]; exact htw
  have hp_norm : ‖(𝒵.grade A).parity x‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hx]
  have hneg := (inner_eq_neg_one_iff_of_norm_eq_one hx hp_norm).mp hpar
  refine ⟨x, hx, hspan, ?_⟩
  simpa only [neg_neg] using congrArg Neg.neg hneg.symm

end Wormholes.TracePairingData.FunctorialQFT
