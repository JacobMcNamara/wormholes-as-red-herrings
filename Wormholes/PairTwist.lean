module
public import Wormholes.ReconstructionStatements

/-!
# Recovering a parity sign on one leg of an even pair

Follow the twisted exchange by the dagger of the double-conjugation
identification on the second leg, then by the ordinary super-braiding.
On a pair of homogeneous vectors of equal parity, this yields the parity
sign on the first leg and three collars on each leg. All arrows in this
construction are defined independently of the realization.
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

namespace AnalyticData
variable (identities : AnalyticData kets)

/-- The composite of the two different exchanges, with a collar on every leg. -/
def pairTwist (A : Obj) (r : ℝ) : bordisms.Hom (disjointUnion.obj A (kets.bar A))
    (disjointUnion.obj A (kets.bar A)) :=
  bordisms.comp (identities.collars.swap (kets.bar A) A r)
    (bordisms.comp (disjointUnion.pair (cylinders.cyl (kets.bar A) r)
      (bordisms.dag (identities.twice.double A r)))
      (identities.twice.exchange A r))

end AnalyticData

namespace Realization
variable {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction)

theorem homogeneous_op {A B : Obj} {p : Bool} {x : 𝒵.evolution.stateSpace A}
    (hx : (𝒵.gradedTensor.grade A).Homogeneous p x) (f : bordisms.Hom A B) :
    (𝒵.gradedTensor.grade B).Homogeneous p (𝒵.evolution.op f x) := by
  unfold Grading.Homogeneous at *
  rw [𝒵.gradedTensor.even_op, hx]
  split <;> simp

theorem inner_𝒯 (A : Obj) (x y : 𝒵.evolution.stateSpace A) :
    inner ℂ (𝒵.𝒯 A x) (𝒵.𝒯 A y) = inner ℂ y x :=
  kets.inner_antiunitary 𝒵.evolution 𝒵.gradedTensor.toFactorization 𝒵.snake A x y

theorem double_dagger_double (A : Obj) (r : ℝ) (hr : 0 < r) (a : 𝒵.evolution.stateSpace A) :
    𝒵.evolution.op (bordisms.dag (identities.twice.double A r)) (𝒵.evolution.op (identities.twice.double A
      r) a) =
      𝒵.evolution.op (cylinders.cyl A r) (𝒵.evolution.op (cylinders.cyl A r) a) := by
  apply ext_inner_left ℂ
  intro x
  rw [𝒵.evolution.adjoint, ContinuousLinearMap.adjoint_inner_right,
    𝒵.𝒯_square_cylinder A r hr, 𝒵.𝒯_square_cylinder A r hr,
    𝒵.inner_𝒯, 𝒵.inner_𝒯,
    ← ContinuousLinearMap.adjoint_inner_right, ← 𝒵.evolution.adjoint, cylinders.self A r hr]

theorem op_pairTwist (A : Obj) (r : ℝ) (hr : 0 < r) (p : Bool)
    (a : 𝒵.evolution.stateSpace A) (b : 𝒵.evolution.stateSpace (kets.bar A))
    (ha : (𝒵.gradedTensor.grade A).Homogeneous p a) (hb : (𝒵.gradedTensor.grade (kets.bar A)).Homogeneous p b) :
    𝒵.evolution.op (identities.pairTwist A r) (𝒵.gradedTensor.pure A (kets.bar A) a b) =
      (if p then (-1 : ℂ) else 1) •
        𝒵.gradedTensor.pure A (kets.bar A) (𝒵.evolution.op (cylinders.cyl A (r+(r+r))) a)
          (𝒵.evolution.op (cylinders.cyl (kets.bar A) (r+(r+r))) b) := by
  simp only [AnalyticData.pairTwist, 𝒵.evolution.comp, ContinuousLinearMap.comp_apply,
    𝒵.exchange A r hr p a b ha hb, 𝒵.gradedTensor.naturality, 𝒵.double_dagger_double A r hr]
  rw [𝒵.symmetry _ _ r hr p p _ _
    (𝒵.homogeneous_op (𝒵.homogeneous_op hb _) _)
    (𝒵.homogeneous_op (𝒵.homogeneous_op ha _) _)]
  simp only [Bool.and_self, cylinders.add _ r _ hr (add_pos hr hr), cylinders.add _ r r hr hr,
    𝒵.evolution.comp, ContinuousLinearMap.comp_apply]

end Realization
end Wormholes.TracePairingData
