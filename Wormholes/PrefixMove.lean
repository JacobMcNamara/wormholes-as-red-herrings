module

public import Wormholes.PassSlice
public import Wormholes.ExternalMove
public import Wormholes.TensorEvaluation

/-!
# Transport of a letter move across a product of arbitrary diagram systems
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

theorem external_mem (i j : ι) (a b : κ)
    (M : Matrix (E i × B (A.withFactor a)) (E j × B b) ℂ)
    (hm : M ∈ (diagrams₂.tensor symmetricLaws diagrams₁).matrixSpace (i,A.withFactor a) (j,b)) :
    externalMove (A.move a b) M ∈ (diagrams₂.tensor symmetricLaws diagrams₁).matrixSpace (i,a)
      (j,A.withDual b) := by
  refine diagrams₂.tensor_induction symmetricLaws diagrams₁ hm (p := fun m =>
    externalMove (A.move a b) m ∈ (diagrams₂.tensor symmetricLaws diagrams₁).matrixSpace (i,a)
      (j,A.withDual b)) ?_ ?_ ?_ ?_
  · intro u hu N hN
    rw [externalMove_tensor]
    exact diagrams₂.kronecker_mem symmetricLaws diagrams₁ hu (A.mem _ _ N hN)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro M N hM hN
    rw [map_add]
    exact Submodule.add_mem _ hM hN
  · intro c M hM
    rw [map_smul]
    exact Submodule.smul_mem _ c hM

include hs in
theorem external_eval_insertDual (T : ∀ p : ι × κ, sectors.Resolution (symmetricLaws.prod (X p.1) (Y p.2)))
    (r : symmetricLaws.prod K J ⟶ O) (s t : ι) (a b : κ)
    (f : J ⟶ symmetricLaws.prod (X s) (Y a)) (g : O ⟶ symmetricLaws.prod (X t) (Y b)) :
    externalMove (A.move a b)
      ((diagrams₂.tensor symmetricLaws diagrams₁).eval cylinders (symmetricLaws.integralSectorDimensions
        sectors) T (s,A.withFactor a) (t,b)
        (imageDagger partitionFunction traceFolds g ≫ A.passFirst k (x s) j o r a f)) =
      (diagrams₂.tensor symmetricLaws diagrams₁).eval cylinders (symmetricLaws.integralSectorDimensions
        sectors) T (s,a) (t,A.withDual b)
        (imageDagger partitionFunction traceFolds (A.passSecond k (x t) j o r b g) ≫ f) := by
  let T' := fun d => Classical.choice (sectors.exists_resolution _ _ (y d).eq)
  apply (diagrams₂.tensor_eval_eq_iff symmetricLaws diagrams₁ (symmetricLaws.integralSectorDimensions sectors)
    T T' _
    (A.external_mem diagrams₂ s t a b _ ((diagrams₂.tensor symmetricLaws diagrams₁).eval_mem cylinders
      (symmetricLaws.integralSectorDimensions sectors) T _ _ _)) _).mpr
  intro p hp
  rw [matrixSlice_externalMove, diagrams₂.matrixSlice_eval symmetricLaws diagrams₁
    (symmetricLaws.integralSectorDimensions sectors) T T' p hp]
  exact A.pass_slice k (x s) (x t) j o T' (hs s) (hs t) p.2 r a b f g


end TensorInsertion
end MorphismDiagrams
end Wormholes.TracePairingData
