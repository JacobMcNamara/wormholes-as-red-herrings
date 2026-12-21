module

public import Wormholes.InsertionCoordinates
public import Wormholes.CrossInsertion
public import Wormholes.TrailInsertion

/-!
# Exact interchange between insertions on separate tensor factors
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


  {J O : ProjectorImage bordisms partitionFunction traceFolds}
  {I : ProjectorImage bordisms partitionFunction traceFolds}
  (A : TensorInsertion symmetricLaws sectors K diagrams₁) (k : K.HSProjector)
  {diagrams₂ : MorphismDiagrams X E x} (D' : TensorInsertion symmetricLaws sectors I diagrams₂)
    (i : I.HSProjector)
  (unitorLaws : boundaryOps.UnitorLaws) (h : symmetricLaws.HeadCoherence (partitionFunction :=
    partitionFunction) (traceFolds := traceFolds) unitorLaws)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
  (ha : ∀ a, symmetricLaws.DualityTensorIdentity (x a) k) (hb : ∀ b, symmetricLaws.DualityTensorIdentity (y b) i)

namespace TensorInsertion

attribute [local irreducible] tensor eval kernelOfHom

include h hi hh ha hb

theorem independent_first (j : J.HSProjector) (a : ι) (b : κ) (f : J ⟶ symmetricLaws.prod (X a) (Y b)) :
    imageDagger partitionFunction traceFolds (symmetricLaws.headSwap i k j).hom ≫
      D'.trailFirst i (y (A.withFactor b)) (symmetricLaws.prodHSProjector k j) (symmetricLaws.prodHSProjector i
        (symmetricLaws.prodHSProjector k j))
        (𝟙 _) a (A.passFirst k (x a) j (symmetricLaws.prodHSProjector k j) (𝟙 _) b f) =
    A.passFirst k (x (D'.withFactor a)) (symmetricLaws.prodHSProjector i j) (symmetricLaws.prodHSProjector k
      (symmetricLaws.prodHSProjector i j))
      (𝟙 _) b (D'.trailFirst i (y b) j (symmetricLaws.prodHSProjector i j) (𝟙 _) a f) := by
  rw [← symmetricLaws.headSwap_unitary, symmetricLaws.headSwap_inv _ _ _ hi, D'.trailFirst_insert _ _ _ hi hh
    (hb _),
    D'.trailFirst_insert _ _ _ hi hh (hb _), A.passFirst_insert _ _ _ (ha _),
    A.passFirst_insert _ _ _ (ha _)]
  have ht := symmetricLaws.cross_insertion (x a) (x (D'.withFactor a)) (y b) (y (A.withFactor b))
    i k unitorLaws h hi (D'.insertion i a) (A.insertion k b)
  simp only [symmetricLaws.leftTensor_comp, Category.assoc] at ht ⊢
  rw [← Category.assoc, ← symmetricLaws.headSwap_natural k i j (symmetricLaws.prodHSProjector (x a) (y b)) f,
    Category.assoc, ht]

theorem independent_exchanges (hp : A.SingleCoord) (hq : D'.SingleCoord) :
    (D'.withSuffix i diagrams₁ hb).Exchanges i (A.withPrefix k diagrams₂ ha) k 1 := by
  rintro T J j ⟨⟨a,b⟩,f,p⟩ q
  rw [one_mul]
  apply congrArg (fun w => (diagrams₂.tensor symmetricLaws diagrams₁).kernelOfHom cylinders
    (symmetricLaws.integralSectorDimensions sectors) T w q)
  change (⟨(D'.withFactor a,A.withFactor b),
    imageDagger partitionFunction traceFolds (symmetricLaws.headSwap i k j).hom ≫
      D'.trailFirst i (y (A.withFactor b)) (symmetricLaws.prodHSProjector k j) (symmetricLaws.prodHSProjector i
        (symmetricLaws.prodHSProjector k j))
        (𝟙 _) a (A.passFirst k (x a) j (symmetricLaws.prodHSProjector k j) (𝟙 _) b f),
    suffixVectorMap (D'.insertVector a) (prefixVectorMap (A.insertVector b) p)⟩ :
      (diagrams₂.tensor symmetricLaws diagrams₁).KernelIndex (symmetricLaws.prod K (symmetricLaws.prod I J))) = _
  rw [A.independent_first k D' i unitorLaws h hi hh ha hb, A.independent_vectors diagrams₂ D' hp hq]
  rfl

end TensorInsertion


end MorphismDiagrams
end Wormholes.TracePairingData
