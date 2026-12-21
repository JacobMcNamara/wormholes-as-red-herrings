module

public import Wormholes.FunctorialQFT

/-!
# Equivalence of the two tensor presentations of a unitary theory

Replacing bilinear factorization by unitaries from the completed Hilbert
tensor product, and then converting back, preserves the entire supplied
theory. The evolution, grading, and boundary action are unchanged.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

universe h i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {boundaryOps : BoundaryOps.{i} kets}

private theorem gradedFactorization_eq_of_data {evolution : EuclideanEvolution.{h} spatial partitionFunction
    cylinders}
    {V W : evolution.GradedFactorization disjointUnion} (hf : V.toFactorization = W.toFactorization)
    (hg : V.grade = W.grade) : V = W := by
  cases V
  cases W
  cases hf
  cases hg
  rfl

namespace FunctorialQFT

private theorem eq_of_data {𝒵₃ 𝒵₃' : FunctorialQFT.{h} boundaryOps partitionFunction}
    (hF : 𝒵₃.evolution = 𝒵₃'.evolution) (hg : HEq 𝒵₃.grade 𝒵₃'.grade)
    (ht : HEq 𝒵₃.tensor 𝒵₃'.tensor) (hm : HEq (@𝒵₃.map) (@𝒵₃'.map)) : 𝒵₃ = 𝒵₃' := by
  cases 𝒵₃
  cases 𝒵₃'
  cases hF
  cases hg
  cases ht
  cases hm
  rfl

/-- Passing through bilinear factorization recovers the original tensor-unitary theory. -/
@[simp]
theorem toFunctorialQFT_toQFTWithBilinearTensorMap (𝒵₃ : FunctorialQFT.{h} boundaryOps partitionFunction) :
    𝒵₃.toQFTWithBilinearTensorMap.toFunctorialQFT = 𝒵₃ := by
  apply eq_of_data (𝒵₃ := 𝒵₃.toQFTWithBilinearTensorMap.toFunctorialQFT) (𝒵₃' := 𝒵₃)
    rfl HEq.rfl ?_ HEq.rfl
  apply heq_of_eq
  funext A B
  exact EuclideanEvolution.Factorization.tensorUnitary_ofTensorUnitary
    𝒵₃.tensor 𝒵₃.tensor_naturality A B

end FunctorialQFT

namespace QFTWithBilinearTensorMap

private theorem eq_of_data {𝒵₁ 𝒵₂ : QFTWithBilinearTensorMap.{h} boundaryOps partitionFunction}
    (hF : 𝒵₁.evolution = 𝒵₂.evolution) (hV : HEq 𝒵₁.gradedTensor 𝒵₂.gradedTensor) (hm : HEq (@𝒵₁.map)
      (@𝒵₂.map)) : 𝒵₁ = 𝒵₂ := by
  cases 𝒵₁
  cases 𝒵₂
  cases hF
  cases hV
  cases hm
  rfl

/-- Passing through completed tensor unitaries recovers the original bilinear theory. -/
@[simp]
theorem toQFTWithBilinearTensorMap_toFunctorialQFT (𝒵₁ : QFTWithBilinearTensorMap.{h} boundaryOps
    partitionFunction) :
    𝒵₁.toFunctorialQFT.toQFTWithBilinearTensorMap = 𝒵₁ := by
  apply eq_of_data (𝒵₁ := 𝒵₁.toFunctorialQFT.toQFTWithBilinearTensorMap) (𝒵₂ := 𝒵₁) rfl ?_ HEq.rfl
  apply heq_of_eq
  apply gradedFactorization_eq_of_data
    (V := 𝒵₁.toFunctorialQFT.toQFTWithBilinearTensorMap.gradedTensor) (W := 𝒵₁.gradedTensor) ?_ rfl
  exact EuclideanEvolution.Factorization.ofTensorUnitary_tensorUnitary 𝒵₁.gradedTensor.toFactorization

end QFTWithBilinearTensorMap

namespace FunctorialQFT

/-- Genuine completed tensor unitaries and bilinear factorization describe
equivalent data, including all specified structural compatibility laws. -/
def unitaryTheoryEquiv : FunctorialQFT.{h} boundaryOps partitionFunction ≃ QFTWithBilinearTensorMap.{h}
    boundaryOps partitionFunction where
  toFun := toQFTWithBilinearTensorMap
  invFun := QFTWithBilinearTensorMap.toFunctorialQFT
  left_inv := toFunctorialQFT_toQFTWithBilinearTensorMap
  right_inv := QFTWithBilinearTensorMap.toQFTWithBilinearTensorMap_toFunctorialQFT

end FunctorialQFT
end Wormholes.TracePairingData
