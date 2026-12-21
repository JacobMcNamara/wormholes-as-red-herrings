module

public import Wormholes.PassNatural
public import Wormholes.TrailingMove

/-!
# Act before a trailing spectator by moving it past the active factor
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

def trailFirst (r : symmetricLaws.prod K J ⟶ O) (a : κ) (f : J ⟶ symmetricLaws.prod (Y a) V) :
    O ⟶ symmetricLaws.prod (Y (A.withFactor a)) V :=
  A.passFirst k v j o r a (f ≫ (symmetricLaws.swapIso (y a) v).hom) ≫
    (symmetricLaws.swapIso (y (A.withFactor a)) v).inv

def trailSecond (r : symmetricLaws.prod K J ⟶ O) (b : κ) (g : O ⟶ symmetricLaws.prod (Y b) V) :
    J ⟶ symmetricLaws.prod (Y (A.withDual b)) V :=
  A.passSecond k v j o r b (g ≫ (symmetricLaws.swapIso (y b) v).hom) ≫
    (symmetricLaws.swapIso (y (A.withDual b)) v).inv

theorem trailFirst_natural (r : symmetricLaws.prod K J ⟶ O) (r' : symmetricLaws.prod K J' ⟶ O')
    (c : J' ⟶ J) (d : O' ⟶ O)
    (h : symmetricLaws.tensorMap (𝟙 K) (imageDagger partitionFunction traceFolds c) ≫ r' = r ≫
      imageDagger partitionFunction traceFolds d)
    (a : κ) (f : J ⟶ symmetricLaws.prod (Y a) V) :
    A.trailFirst k v j' o' r' a (c ≫ f) = d ≫ A.trailFirst k v j o r a f := by
  rw [trailFirst, trailFirst, Category.assoc, A.passFirst_natural k v j o j' o' r r' c d h,
    Category.assoc]

theorem trailing_mem (diagrams₂ : MorphismDiagrams X E x) (i j : ι) (a b : κ)
    (M : Matrix (B (A.withFactor a) × E i) (B b × E j) ℂ)
    (hm : M ∈ (diagrams₁.tensor symmetricLaws diagrams₂).matrixSpace (A.withFactor a,i) (b,j)) :
    trailingMove (A.move a b) M ∈ (diagrams₁.tensor symmetricLaws diagrams₂).matrixSpace (a,i)
      (A.withDual b,j) := by
  refine diagrams₁.tensor_induction symmetricLaws diagrams₂ hm (p := fun m =>
    trailingMove (A.move a b) m ∈ (diagrams₁.tensor symmetricLaws diagrams₂).matrixSpace (a,i)
      (A.withDual b,j)) ?_ ?_ ?_ ?_
  · intro N hN u hu
    rw [trailingMove_tensor]
    exact diagrams₁.kronecker_mem symmetricLaws diagrams₂ (A.mem _ _ N hN) hu
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro M N hM hN
    rw [map_add]
    exact Submodule.add_mem _ hM hN
  · intro c M hM
    rw [map_smul]
    exact Submodule.smul_mem _ c hM


end TensorInsertion
end MorphismDiagrams
end Wormholes.TracePairingData
