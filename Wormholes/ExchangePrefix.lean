module

public import Wormholes.ExchangeSlice

/-!
# Exchange persists after adjoining an external first factor

Split the enlarged kernel into kernels on the original diagram system.
Each slice carries the external factor as a trailing dual reference,
where the pentagon transports the original exchange identity.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical Kronecker

namespace Wormholes.TracePairingData.MorphismDiagrams.TensorInsertion

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {symmetricLaws : boundaryOps.SymmetricLaws} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
  {ι κ : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ d, Fintype (E d)] [∀ d, Fintype (B d)]
  {x : ∀ d, (X d).HSProjector} {y : ∀ d, (Y d).HSProjector}
  {K I : ProjectorImage bordisms partitionFunction traceFolds} {diagrams₁ : MorphismDiagrams Y B y}
  (A : TensorInsertion symmetricLaws sectors K diagrams₁) (k : K.HSProjector)
  (A' : TensorInsertion symmetricLaws sectors I diagrams₁) (i : I.HSProjector)
  (diagrams₂ : MorphismDiagrams X E x)

attribute [local irreducible] kernelOfHom tensor eval

/-- Two letters retain their exchange identity after an arbitrary independent prefix. -/
theorem exchanges_withPrefix
    (hs : ∀ d, symmetricLaws.DualityTensorIdentity (x d) k) (hs' : ∀ d, symmetricLaws.DualityTensorIdentity
      (x d) i)
    (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    {e : ℂ} (h : A.Exchanges k A' i e) :
    (A.withPrefix k diagrams₂ hs).Exchanges k (A'.withPrefix i diagrams₂ hs') i e := by
  rintro T J j ⟨⟨d,a⟩,f,p⟩ ⟨⟨l,b⟩,g,q⟩
  let T' := fun a => Classical.choice (sectors.exists_resolution (Y a) (y a).ket (y a).eq)
  change (diagrams₂.tensor symmetricLaws diagrams₁).kernelOfHom cylinders
    (symmetricLaws.integralSectorDimensions sectors) T
      ⟨(d, A.withFactor (A'.withFactor a)), _, _⟩ ⟨(l,b),g,q⟩ =
    e * (diagrams₂.tensor symmetricLaws diagrams₁).kernelOfHom cylinders
      (symmetricLaws.integralSectorDimensions sectors) T
      ⟨(d, A'.withFactor (A.withFactor a)), _, _⟩ ⟨(l,b),g,q⟩
  dsimp only [insertFactor, adjointPair, withPrefix]
  rw [diagrams₂.split_kernel symmetricLaws diagrams₁ T T' (symmetricLaws.prodHSProjector i
    (symmetricLaws.prodHSProjector k j)),
    diagrams₂.split_kernel symmetricLaws diagrams₁ T T' (symmetricLaws.prodHSProjector i
      (symmetricLaws.prodHSProjector k j))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [splitLeft_reference (symmetricLaws.prodHSProjector k (symmetricLaws.prodHSProjector i j))
    (symmetricLaws.prodHSProjector i (symmetricLaws.prodHSProjector k j)) (symmetricLaws.headSwap k i j).hom]
  rw [A.splitLeft_first k (symmetricLaws.prodHSProjector i j) (symmetricLaws.prodHSProjector k
    (symmetricLaws.prodHSProjector i j))
    (𝟙 _) (hs d) (hs l),
    A'.splitLeft_first i j (symmetricLaws.prodHSProjector i j) (𝟙 _) (hs' d) (hs' l),
    A'.splitLeft_first i (symmetricLaws.prodHSProjector k j) (symmetricLaws.prodHSProjector i
      (symmetricLaws.prodHSProjector k j))
      (𝟙 _) (hs' d) (hs' l),
    A.splitLeft_first k j (symmetricLaws.prodHSProjector k j) (𝟙 _) (hs d) (hs l)]
  exact A.exchanges_atSpectator k A' i hp h T' j l x _ _

end Wormholes.TracePairingData.MorphismDiagrams.TensorInsertion
