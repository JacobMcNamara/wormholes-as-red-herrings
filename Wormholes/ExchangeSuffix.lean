module

public import Wormholes.InsertionSymmetry
public import Wormholes.InsertionBasisRightFactor

/-!
# Transporting letter exchanges to a trailing spectator
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}

open CategoryTheory Matrix
open scoped Kronecker Classical

namespace MorphismDiagrams.TensorInsertion

variable {boundaryOps : BoundaryOps kets} {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ i, Fintype (E i)] [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  {symmetricLaws : boundaryOps.SymmetricLaws} {sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds}
  {K : ProjectorImage bordisms partitionFunction traceFolds} {diagrams₁ : MorphismDiagrams Y B y}
  (diagrams₂ : MorphismDiagrams X E x)

attribute [local irreducible] MorphismDiagrams.tensor MorphismDiagrams.eval MorphismDiagrams.matrixSpace

private def exchangeSwapState {J : ProjectorImage bordisms partitionFunction traceFolds}
    (p : (diagrams₁.tensor symmetricLaws diagrams₂).KernelIndex J) :
      (diagrams₂.tensor symmetricLaws diagrams₁).KernelIndex J where
  label := (p.label.2, p.label.1)
  morphism := p.morphism ≫ (symmetricLaws.swapIso (y p.label.1) (x p.label.2)).hom
  vector := p.vector ∘ Prod.swap

private theorem exchangeSwap_pairing {I J V W : Type*}
    [Fintype I] [Fintype J] [Fintype V] [Fintype W]
    (M : Matrix (I × V) (J × W) ℂ) (a : V × I → ℂ) (b : W × J → ℂ) :
    star a ⬝ᵥ (M.submatrix Prod.swap Prod.swap).mulVec b =
      star (a ∘ Prod.swap) ⬝ᵥ M.mulVec (b ∘ Prod.swap) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, Function.comp_apply, Prod.swap, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro v _
  exact Finset.sum_comm

private theorem exchangeSwapState_kernel
    (T : ∀ p : κ × ι, sectors.Resolution (symmetricLaws.prod (Y p.1) (X p.2)))
    (T' : ∀ p : ι × κ, sectors.Resolution (symmetricLaws.prod (X p.1) (Y p.2)))
    {J : ProjectorImage bordisms partitionFunction traceFolds} (p q :
      (diagrams₁.tensor symmetricLaws diagrams₂).KernelIndex J) :
    (diagrams₁.tensor symmetricLaws diagrams₂).kernelOfHom cylinders (symmetricLaws.integralSectorDimensions
      sectors) T p q =
      (diagrams₂.tensor symmetricLaws diagrams₁).kernelOfHom cylinders (symmetricLaws.integralSectorDimensions
        sectors) T'
        (exchangeSwapState diagrams₂ p) (exchangeSwapState diagrams₂ q) := by
  rcases p with ⟨⟨a, i⟩, f, v⟩
  rcases q with ⟨⟨b, j⟩, g, w⟩
  change star v ⬝ᵥ ((diagrams₁.tensor symmetricLaws diagrams₂).eval cylinders
    (symmetricLaws.integralSectorDimensions sectors) T (a,i) (b,j)
      (imageDagger partitionFunction traceFolds g ≫ f)).mulVec w =
    star (v ∘ Prod.swap) ⬝ᵥ
      ((diagrams₂.tensor symmetricLaws diagrams₁).eval cylinders (symmetricLaws.integralSectorDimensions
        sectors) T' (i,a) (j,b)
        (imageDagger partitionFunction traceFolds (g ≫ (symmetricLaws.swapIso (y b) (x j)).hom) ≫
          f ≫ (symmetricLaws.swapIso (y a) (x i)).hom)).mulVec (w ∘ Prod.swap)
  rw [diagrams₁.tensor_eval_flip symmetricLaws diagrams₂ (symmetricLaws.integralSectorDimensions sectors) T T',
    exchangeSwap_pairing]
  simp only [imageDagger_comp, ← symmetricLaws.swapIso_unitary, Category.assoc]

private theorem exchangeSwapState_forward (A : TensorInsertion symmetricLaws sectors K diagrams₁)
    (k : K.HSProjector)
    (hs : ∀ i, symmetricLaws.DualityTensorIdentity (x i) k)
    {J O : ProjectorImage bordisms partitionFunction traceFolds} (j : J.HSProjector) (o : O.HSProjector)
    (r : symmetricLaws.prod K J ⟶ O) (p : (diagrams₁.tensor symmetricLaws diagrams₂).KernelIndex J) :
    exchangeSwapState diagrams₂ (((A.withSuffix k diagrams₂ hs).adjointPair j o r).forward p) =
      ((A.withPrefix k diagrams₂ hs).adjointPair j o r).forward (exchangeSwapState diagrams₂ p) := by
  rcases p with ⟨⟨a,i⟩, f, v⟩
  simp only [exchangeSwapState, adjointPair, withSuffix, withPrefix, trailFirst,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

private theorem exchangeSwapState_reference {J O : ProjectorImage bordisms partitionFunction traceFolds}
    (f : J ⟶ O) (p : (diagrams₁.tensor symmetricLaws diagrams₂).KernelIndex J) :
    exchangeSwapState diagrams₂
        (((diagrams₁.tensor symmetricLaws diagrams₂).referencePair cylinders
          (symmetricLaws.integralSectorDimensions sectors) f).forward p) =
      ((diagrams₂.tensor symmetricLaws diagrams₁).referencePair cylinders
        (symmetricLaws.integralSectorDimensions sectors) f).forward
        (exchangeSwapState diagrams₂ p) := by
  rcases p with ⟨⟨a,i⟩, g, v⟩
  simp only [exchangeSwapState, referencePair, Category.assoc]

/-- Exchanging the tensor factors transports the exchange law for a
leading spectator to the corresponding law for a trailing spectator. -/
theorem exchanges_withSuffix_of_prefix
    (A : TensorInsertion symmetricLaws sectors K diagrams₁) (k : K.HSProjector)
    {I : ProjectorImage bordisms partitionFunction traceFolds} (A' : TensorInsertion symmetricLaws sectors
      I diagrams₁) (i : I.HSProjector)
    (diagrams₂ : MorphismDiagrams X E x)
    (hs : ∀ d, symmetricLaws.DualityTensorIdentity (x d) k)
    (hs' : ∀ d, symmetricLaws.DualityTensorIdentity (x d) i) {e : ℂ}
    (h : (A.withPrefix k diagrams₂ hs).Exchanges k (A'.withPrefix i diagrams₂ hs') i e) :
    (A.withSuffix k diagrams₂ hs).Exchanges k (A'.withSuffix i diagrams₂ hs') i e := by
  intro T J j p q
  let T' := fun d : ι × κ => Classical.choice (sectors.exists_resolution _ _
    (symmetricLaws.prodHSProjector (x d.1) (y d.2)).eq)
  simp_rw [exchangeSwapState_kernel diagrams₂ T T', exchangeSwapState_reference, insertFactor,
    exchangeSwapState_forward]
  exact h T' j (exchangeSwapState diagrams₂ p) (exchangeSwapState diagrams₂ q)

end MorphismDiagrams.TensorInsertion
end Wormholes.TracePairingData
