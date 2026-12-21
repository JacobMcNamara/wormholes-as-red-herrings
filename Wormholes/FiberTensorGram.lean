module

public import Wormholes.RowGram
public import Wormholes.TensoratorOrthogonal

/-!
# Product inner products for pairs of generating columns
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

variable {i j l m : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}
  (tensorators : symmetricLaws.TensoratorMatrices sectors)

private theorem weighted_inner {E ι : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v v' : ι → E) (c c' : ι → ℂ) (t : ℂ)
    (h : ∀ r s, inner ℂ (v r) (v' s) = if r = s then t else 0) :
    inner ℂ (∑ r, c r • v r) (∑ s, c' s • v' s) = (∑ r, star (c r) * c' r) * t := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r]
  · simp [RCLike.star_def, mul_assoc, mul_left_comm]
  · intro s _ hs
    rw [ite_eq_right hs, mul_zero]
  · simp

private theorem weighted_zero {E ι κ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : ι → E) (v' : κ → E) (c : ι → ℂ) (c' : κ → ℂ)
    (h : ∀ r s, inner ℂ (v r) (v' s) = 0) :
    inner ℂ (∑ r, c r • v r) (∑ s, c' s • v' s) = 0 := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, h, mul_zero,
    Finset.sum_const_zero]

theorem tensoratorOnBasis_gram (a a' : FiberIndex cylinders sectors i) (b b' : FiberIndex cylinders sectors j)
    (f f' : sectors.rep i ⟶ X) (g g' : sectors.rep j ⟶ Y) :
    inner ℂ (symmetricLaws.tensoratorOnBasis sectors tensorators a b f g)
      (symmetricLaws.tensoratorOnBasis sectors tensorators a' b' f' g') =
      inner ℂ (sectors.basisTensor cylinders a f) (sectors.basisTensor cylinders a' f') * inner ℂ
        (sectors.basisTensor cylinders b g) (sectors.basisTensor cylinders b' g') := by
  unfold tensoratorOnBasis
  erw [weighted_inner _ _ _ _ _ (symmetricLaws.fusionSummandVector_gram sectors f f' g g'),
    symmetricLaws.entry_gram sectors tensorators i j a a' b b',
    sectors.basisTensor_gram, sectors.basisTensor_gram]
  by_cases h₁ : a = a' <;> by_cases h₂ : b = b' <;> simp [h₁,h₂]

theorem tensorBasic_gram (A B : Obj) (x x' : sectors.BasisTensorIndex cylinders A)
    (y y' : sectors.BasisTensorIndex cylinders B) :
    inner ℂ (symmetricLaws.tensorBasic sectors tensorators A B x y)
      (symmetricLaws.tensorBasic sectors tensorators A B x' y') =
      inner ℂ (sectors.basic cylinders A x) (sectors.basic cylinders A x') * inner ℂ (sectors.basic cylinders
        B y) (sectors.basic cylinders B y') := by
  rcases x with ⟨i,a,f⟩
  rcases x' with ⟨l,a',f'⟩
  rcases y with ⟨j,b,g⟩
  rcases y' with ⟨m,b',g'⟩
  by_cases he : (i,j) = (l,m)
  · cases Prod.mk.inj he with
    | intro hi hj =>
      subst l
      subst m
      exact symmetricLaws.tensoratorOnBasis_gram sectors tensorators a a' b b' f f' g g'
  dsimp only [tensorBasic, SectorRepresentatives.basic, tensoratorOnBasis]
  have hz := symmetricLaws.fusionSummandVector_orthogonal sectors he f g f' g'
  have hz' : inner ℂ (sectors.basisTensor cylinders a f) (sectors.basisTensor cylinders a' f') *
      inner ℂ (sectors.basisTensor cylinders b g) (sectors.basisTensor cylinders b' g') = 0 := by
    by_cases h : i = l
    · have hh : j ≠ m := fun h' => he (Prod.ext h h')
      rw [sectors.basisTensor_orthogonal cylinders hh, mul_zero]
    rw [sectors.basisTensor_orthogonal cylinders h, zero_mul]
  erw [hz']
  exact weighted_zero _ _ _ _ hz

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
