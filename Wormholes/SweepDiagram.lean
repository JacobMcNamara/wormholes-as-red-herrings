module

public import Wormholes.MoveFirstFactor
public import Wormholes.BlockStep
public import Wormholes.PowerFamily
public import Wormholes.PowerHeadSwap
public import Wormholes.WordBlockSwap

/-!
# Every exchange of two leading powers is a positive diagram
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

theorem MorphismDiagrams.identity_any {ι : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds}
    {E : ι → Type*} [∀ j, Fintype (E j)] {x : ∀ j, (X j).HSProjector}
    (diagrams : MorphismDiagrams X E x) (j : ι) [d : DecidableEq (E j)] :
    (1, 𝟙 (X j)) ∈ diagrams.hom j j := by
  have he : d = Classical.typeDecidableEq (E j) := Subsingleton.elim _ _
  subst d
  exact diagrams.identity j

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)
  (h : symmetricLaws.HeadCoherence (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds) unitorLaws)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))

theorem powerFamily_firstSwap (m : ℕ) :
    (gradedWord (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) (m+2) (Equiv.swap 0 1),
      (symmetricLaws.powerAction sectors i (m+2) (Equiv.swap 0 1)).hom) ∈
      (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom (m+2) (m+2) := by
  unfold powerFamilyDiagrams
  rw [MorphismDiagrams.family_diag]
  exact Submodule.subset_span ⟨Equiv.swap 0 1, rfl⟩

include h hi

theorem powerFamily_moveFirstFactor (b m : ℕ) :
    (firstFactorSwap (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) b m,
      symmetricLaws.moveFirstFactor sectors unitorLaws i b m) ∈
      (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom (m+1+b) (m+b+1) := by
  induction b with
  | zero =>
    rw [firstFactorSwap_zero, symmetricLaws.moveFirstFactor_zero sectors unitorLaws i h hi]
    exact (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).identity_any (m+1)
  | succ b ih =>
    rw [firstFactorSwap_succ _ (symmetricLaws.sign_sq twistLaws sectors i),
      symmetricLaws.moveFirstFactor_succ sectors unitorLaws i h hi, ← symmetricLaws.powerAction_headSwap
      sectors i (m+b)]
    exact (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).comp _ _
      (symmetricLaws.powerFamilyDiagrams_pad sectors twistLaws i _ ih)
        (symmetricLaws.powerFamily_firstSwap sectors twistLaws i (m+b))

theorem powerFamily_blockSweep (a b m : ℕ) :
    (blockSwap (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) a b m,
      symmetricLaws.blockSweep sectors unitorLaws i a b m) ∈
      (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom (m+a+b) (m+b+a) := by
  induction a with
  | zero =>
    rw [blockSwap_zero, symmetricLaws.blockSweep_zero sectors unitorLaws i h]
    exact (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).identity_any (m+b)
  | succ a ih =>
    rw [blockSwap_succ, symmetricLaws.blockSweep_step sectors unitorLaws i h]
    exact (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).comp _ _
      (symmetricLaws.powerFamily_moveFirstFactor sectors unitorLaws twistLaws i h hi b (m+a))
        (symmetricLaws.powerFamilyDiagrams_pad sectors twistLaws i _ ih)


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
