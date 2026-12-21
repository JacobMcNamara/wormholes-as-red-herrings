module

public import Wormholes.TensorFlip
public import Wormholes.PrefixMove
public import Wormholes.InsertionOnLeft

/-!
# The evaluation identity for insertion in the first tensor factor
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

namespace MorphismDiagrams
variable {boundaryOps : BoundaryOps kets} {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ i, Fintype (E i)] [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  {symmetricLaws : boundaryOps.SymmetricLaws} {sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds}
  {K : ProjectorImage bordisms partitionFunction traceFolds} {diagrams₁ : MorphismDiagrams Y B y}

namespace TensorInsertion
variable (A : TensorInsertion symmetricLaws sectors K diagrams₁) (k : K.HSProjector)
  {V V' J O J' O' : ProjectorImage bordisms partitionFunction traceFolds}
  (v : V.HSProjector) (v' : V'.HSProjector)
  (j : J.HSProjector) (o : O.HSProjector) (j' : J'.HSProjector) (o' : O'.HSProjector)
  (diagrams₂ : MorphismDiagrams X E x) (hs : ∀ i, symmetricLaws.DualityTensorIdentity (x i) k)

include hs in
theorem trailing_eval_insertDual (T : ∀ p : κ × ι, sectors.Resolution (symmetricLaws.prod (Y p.1) (X p.2)))
    (r : symmetricLaws.prod K J ⟶ O) (s t : ι) (a b : κ)
    (f : J ⟶ symmetricLaws.prod (Y a) (X s)) (g : O ⟶ symmetricLaws.prod (Y b) (X t)) :
    trailingMove (A.move a b)
      ((diagrams₁.tensor symmetricLaws diagrams₂).eval cylinders (symmetricLaws.integralSectorDimensions
        sectors) T (A.withFactor a,s) (b,t)
        (imageDagger partitionFunction traceFolds g ≫ A.trailFirst k (x s) j o r a f)) =
      (diagrams₁.tensor symmetricLaws diagrams₂).eval cylinders (symmetricLaws.integralSectorDimensions
        sectors) T (a,s) (A.withDual b,t)
        (imageDagger partitionFunction traceFolds (A.trailSecond k (x t) j o r b g) ≫ f) := by
  let T' := fun p : ι × κ => Classical.choice (sectors.exists_resolution _ _
    (symmetricLaws.prodHSProjector (x p.1) (y p.2)).eq)
  rw [diagrams₁.tensor_eval_flip symmetricLaws diagrams₂ (symmetricLaws.integralSectorDimensions sectors) T T',
    diagrams₁.tensor_eval_flip symmetricLaws diagrams₂ (symmetricLaws.integralSectorDimensions sectors) T T',
      trailingMove_submatrix]
  have he := A.external_eval_insertDual k j o diagrams₂ hs T' r s t a b
    (f ≫ (symmetricLaws.swapIso (y a) (x s)).hom) (g ≫ (symmetricLaws.swapIso (y b) (x t)).hom)
  have hd (A B : ProjectorImage bordisms partitionFunction traceFolds) (a : A.HSProjector) (b : B.HSProjector) :
      imageDagger partitionFunction traceFolds (symmetricLaws.swapIso a b).inv =
        (symmetricLaws.swapIso a b).hom := by
    rw [symmetricLaws.swapIso_unitary, imageDagger_invol]
  simp only [trailFirst, trailSecond, imageDagger_comp, hd, ← symmetricLaws.swapIso_unitary,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] at he ⊢
  rw [he]


end TensorInsertion
end MorphismDiagrams
end Wormholes.TracePairingData
