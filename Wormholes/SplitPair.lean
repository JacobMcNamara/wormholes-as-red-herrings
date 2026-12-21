module

public import Wormholes.InsertionOnTensorProduct

/-!
# Joint column and row products in terms of the original state kernel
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
  (A A' : TensorInsertion symmetricLaws sectors K diagrams₁) (k : K.HSProjector) (j : J.HSProjector)
    (o : O.HSProjector)
  (r : symmetricLaws.prod K J ⟶ O) {i l : ι}
  (diagrams₂ : MorphismDiagrams X E x) (hs : ∀ i, symmetricLaws.DualityTensorIdentity (x i) k)
  (T : ∀ p : ι × κ, sectors.Resolution (symmetricLaws.prod (X p.1) (Y p.2)))
  (T' : ∀ a, sectors.Resolution (Y a))

namespace TensorInsertion

local notation "kt" => kernelOfHom (diagrams₂.tensor symmetricLaws diagrams₁) cylinders
  (symmetricLaws.integralSectorDimensions sectors) T
local notation "kl" => kernelOfHom diagrams₁ cylinders (symmetricLaws.integralSectorDimensions sectors) T'
attribute [local irreducible] kernelOfHom tensor eval

theorem split_columns (a b : κ) (f : J ⟶ symmetricLaws.prod (X i) (Y a)) (g : J ⟶ symmetricLaws.prod (X l) (Y b))
    (p : E i × B a → ℂ) (q : E l × B b → ℂ) :
    kt (((A.withPrefix k diagrams₂ hs).adjointPair j o r).forward ⟨(i,a),f,p⟩)
      (((A'.withPrefix k diagrams₂ hs).adjointPair j o r).forward ⟨(l,b),g,q⟩) =
    ∑ u : E i, ∑ v : E l, kl
      ((A.atSpectator k j o r l x).forward
        (splitLeft (x := x) symmetricLaws diagrams₁ j (diagrams₂.entryArrow symmetricLaws diagrams₁ i l u
          v) a f p u))
      ((A'.atSpectator k j o r l x).forward (splitRight (x := x) symmetricLaws diagrams₁ j b g q v)) := by
  refine (diagrams₂.split_kernel symmetricLaws diagrams₁ T T' o (A.withFactor a) (A'.withFactor b)
    (A.passFirst k (x i) j o r a f)
    (A'.passFirst k (x l) j o r b g) (prefixVectorMap (A.insertVector a) p)
    (prefixVectorMap (A'.insertVector b) q)).trans ?_
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [A.splitLeft_first k j o r (hs i) (hs l), A'.splitRight_first]

theorem split_rows (a b : κ) (f : O ⟶ symmetricLaws.prod (X i) (Y a)) (g : O ⟶ symmetricLaws.prod (X l) (Y b))
    (p : E i × B a → ℂ) (q : E l × B b → ℂ) :
    kt (((A.withPrefix k diagrams₂ hs).adjointPair j o r).backward ⟨(i,a),f,p⟩)
      (((A.withPrefix k diagrams₂ hs).adjointPair j o r).backward ⟨(l,b),g,q⟩) =
    ∑ u : E i, ∑ v : E l, kl
      ((A.atSpectator k j o r l x).backward
        (splitLeft (x := x) symmetricLaws diagrams₁ o (diagrams₂.entryArrow symmetricLaws diagrams₁ i l u
          v) a f p u))
      ((A.atSpectator k j o r l x).backward (splitRight (x := x) symmetricLaws diagrams₁ o b g q v)) := by
  let adjointPair := (A.withPrefix k diagrams₂ hs).adjointPair j o r
  have hp : kt (adjointPair.backward ⟨(i,a),f,p⟩) (adjointPair.backward ⟨(l,b),g,q⟩) =
      kt ⟨(i,a),f,p⟩ (adjointPair.forward (adjointPair.backward ⟨(l,b),g,q⟩)) := by
    rw [← kernelOfHom_star (diagrams₂.tensor symmetricLaws diagrams₁) cylinders
      (symmetricLaws.integralSectorDimensions sectors) T j, ← adjointPair.adjoint T,
      kernelOfHom_star (diagrams₂.tensor symmetricLaws diagrams₁) cylinders
        (symmetricLaws.integralSectorDimensions sectors) T o]
  refine hp.trans ((diagrams₂.split_kernel symmetricLaws diagrams₁ T T' o a (A.withFactor (A.withDual b)) f
    (A.passFirst k (x l) j o r (A.withDual b) (A.passSecond k (x l) j o r b g)) p
    (prefixVectorMap (A.insertVector (A.withDual b)) (prefixVectorMap (A.insertDualVector b) q))).trans ?_)
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [A.splitRight_first, A.splitRight_second, ← kernelOfHom_star diagrams₁ cylinders
    (symmetricLaws.integralSectorDimensions sectors) T'
    (symmetricLaws.prodHSProjector o (symmetricLaws.dualHSProjector (x l))), (A.atSpectator k j o r l x).adjoint,
    kernelOfHom_star diagrams₁ cylinders (symmetricLaws.integralSectorDimensions sectors) T'
      (symmetricLaws.prodHSProjector j (symmetricLaws.dualHSProjector (x l)))]

end TensorInsertion


end MorphismDiagrams
end Wormholes.TracePairingData
