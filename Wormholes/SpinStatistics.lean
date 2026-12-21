module

public import Wormholes.SpinStatisticsPositivity
public import Wormholes.SpinPositive

/-!
# Spin–statistics for unitary QFTs

The twist automorphism θ_B acts on ℋ̃_B as fermion parity, as in
§3.2 and the discussion after Definition 4.6. The unitary
(−1)^F̂_B θ̂_B is positive by gluing two cylinder kets and applying
non-degeneracy (4.8). A positive unitary is the identity.

Consequently we can use the equation θ̂_B = (−1)^F̂_B in
`QFTWithSpinStatistics` without imposing a further axiom on the QFT.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

universe h i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps.{i} kets}
  {identities : AnalyticData kets}

namespace QFTWithBilinearTensorMap

variable (𝒵 : QFTWithBilinearTensorMap.{h} boundaryOps partitionFunction)

/-- The boundary twist acts by the parity operator on every state. -/
theorem spin_statistics (hX : boundaryOps.IsomorphismsOnCylinders identities) (twistLaws :
    boundaryOps.TwistLaws) (A : Obj) (x : 𝒵.evolution.stateSpace A) :
    𝒵.map (boundaryOps.twist A) x = (𝒵.gradedTensor.grade A).parity x := by
  apply (𝒵.gradedTensor.grade A).parity.injective
  rw [(𝒵.gradedTensor.grade A).involutive]
  exact unitary_eq_id_of_positive (𝒵.parityCompTwist A) (𝒵.parityCompTwist_positive hX twistLaws A) x

/-- Supply the spin–statistics law without modifying any operator or space. -/
def toQFTWithSpinStatistics (hX : boundaryOps.IsomorphismsOnCylinders identities) (twistLaws :
    boundaryOps.TwistLaws) : QFTWithSpinStatistics boundaryOps partitionFunction where
  toQFTWithBilinearTensorMap := 𝒵
  twist := 𝒵.spin_statistics hX twistLaws

/-- Imposing the spin–statistics equation does not change the type of theories
up to equivalence. -/
def equivQFTWithSpinStatistics (hX : boundaryOps.IsomorphismsOnCylinders identities) (twistLaws :
    boundaryOps.TwistLaws) :
    QFTWithBilinearTensorMap.{h} boundaryOps partitionFunction ≃ QFTWithSpinStatistics.{h} boundaryOps
      partitionFunction where
  toFun N := N.toQFTWithSpinStatistics hX twistLaws
  invFun := QFTWithSpinStatistics.toQFTWithBilinearTensorMap
  left_inv _ := rfl
  right_inv _ := rfl

end QFTWithBilinearTensorMap
end Wormholes.TracePairingData
