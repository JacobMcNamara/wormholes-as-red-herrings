module

public import Wormholes.BUCanonicalTFD

/-!
# The thermofield double and the thermal partition function

The inner product of cylinder kets at s, t > 0 glues the cylinders
to give the trace at s+t. Taking s = t = β/2 computes the squared
norm of the thermofield double (5.13).
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {disjointUnion : bordisms.TensorData} (kets : KetBordisms spatial disjointUnion cylinders)

theorem EuclideanEvolution.ketBordism_gram (evolution : EuclideanEvolution spatial partitionFunction cylinders)
    {A B : Obj} (f g : bordisms.Hom A B) :
    inner ℂ (evolution.op (kets.ketBordism A B f) evolution.one) (evolution.op (kets.ketBordism A B g)
      evolution.one) =
      partitionFunction.ζ (bordisms.tracePairing f g) := by
  rw [← kets.tracePairing_ketBordism f g, tracePairing, zeta_trace_empty spatial,
    ← ContinuousLinearMap.adjoint_inner_right, ← evolution.adjoint,
    ← ContinuousLinearMap.comp_apply, ← evolution.comp, evolution.scalar, smul_apply,
    ContinuousLinearMap.id_apply, inner_smul_right, inner_self_eq_norm_sq_to_K,
    evolution.norm_one]
  simp

namespace CBU

universe w
variable {traceFolds : bordisms.TraceFolds} (sectors : SectorRepresentatives bordisms partitionFunction
  traceFolds)

set_option maxHeartbeats 135000
set_option synthInstance.maxHeartbeats 80000

attribute [local irreducible] cylinderVector extendedBoundary embedding

theorem cylinderVector_inner (A : Obj) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    inner ℂ (cylinderVector.{w} sectors spatial cylinders kets A s) (cylinderVector sectors spatial cylinders
      kets A t) =
      partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A (s + t))) := by
  refine ((extendedBoundary.{w} sectors cylinders (disjointUnion.obj A (kets.bar A))).inner_map_map _
    _).symm.trans ?_
  have h := EuclideanEvolution.ketBordism_gram kets (sectors.fiberEvolution cylinders spatial)
    (cylinders.cyl A s) (cylinders.cyl A t)
  rw [tracePairing, cylinders.self A s hs] at h
  rw [cylinders.add A s t hs ht]
  simp only [cylinderVector_compare, ← sectors.fiberEvolution_one cylinders spatial]
  exact h

theorem cylinderVector_norm (A : Obj) (β : ℝ) (hβ : 0 < β) :
    (‖cylinderVector.{w} sectors spatial cylinders kets A (β / 2)‖ : ℂ) ^ 2 =
      partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A β)) := by
  have h := cylinderVector_inner.{w} kets sectors A _ _ (half_pos hβ) (half_pos hβ)
  rw [add_halves, inner_self_eq_norm_sq_to_K] at h
  exact h

theorem thermal_sum_of_norms (A : Obj) {ι : Type*} (energy : ι → ℝ)
    (β : ℝ) (hβ : 0 < β) (h : HasSum (fun i => Real.exp (-(β / 2) * energy i) ^ 2)
      (‖cylinderVector.{w} sectors spatial cylinders kets A (β / 2)‖ ^ 2)) :
    HasSum (fun i => (Real.exp (-β * energy i) : ℂ)) (partitionFunction.ζ (bordisms.bordismTrace
      (cylinders.cyl A β))) := by
  rw [← cylinderVector_norm.{w} kets sectors A β hβ, ← Complex.ofReal_pow]
  refine (h.mapL Complex.ofRealCLM).congr_fun ?_
  intro i
  change (Real.exp (-β * energy i) : ℂ) = (↑(Real.exp (-(β / 2) * energy i) ^ 2) : ℂ)
  rw [sq, ← Real.exp_add]
  congr 2
  ring

variable {kets} {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  (boundaryGeometry : boundaryOps.BoundaryGeometry)
    (tensorators : symmetricLaws.TensoratorMatrices sectors)
      (hT : tensorators ∈ symmetricLaws.coherentTensorators sectors boundaryGeometry.unitorLaws
      boundaryGeometry.twistLaws)

local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "𝒵obj" => extendedSpace sectors cylinders
local notation "𝒵map" => extendedMap sectors cylinders

include hT in
theorem extendedTFD_partition (A : Obj) {I : Type*}
    (v : HilbertBasis I ℂ (𝒵obj (embedding.{w}.obj d[A]))) (energy : I → ℝ)
    (hv : ∀ i t, 0 < t → 𝒵map (embedding.map (vNOfBordism partitionFunction traceFolds (cylinders.cyl A t)))
      (v i) =
      (Real.exp (-t * energy i) : ℂ) • v i)
    (β : ℝ) (hβ : 0 < β) :
    HasSum (fun i => (Real.exp (-β * energy i) : ℂ)) (partitionFunction.ζ (bordisms.bordismTrace
      (cylinders.cyl A β))) := by
  apply thermal_sum_of_norms.{w} kets sectors A energy β hβ
  refine (extendedTFD_norm_sq symmetricLaws boundaryGeometry sectors tensorators hT A v (β / 2)
    (half_pos hβ)).congr_fun ?_
  intro i
  rw [hv i _ (half_pos hβ), norm_smul, v.orthonormal.norm_eq_one, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

end CBU

end Wormholes.TracePairingData
