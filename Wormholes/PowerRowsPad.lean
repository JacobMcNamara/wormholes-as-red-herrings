module

public import Wormholes.PowerRows
public import Wormholes.AppendMap

/-!
# Adding an arbitrary positive block to a permutation diagram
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


variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)

theorem powerFamily_blockPad (n m l : ℕ) (p)
    (hp : p ∈ (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom m l) :
    (wordPadBlock (sectors.d cylinders i) n m l p.1, symmetricLaws.appendMap sectors unitorLaws i n m l p.2) ∈
      (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom (m+n) (l+n) := by
  induction n with
  | zero =>
    rw [wordPadBlock_zero, symmetricLaws.appendMap_zero]
    exact hp
  | succ n ih =>
    have h := symmetricLaws.powerFamilyDiagrams_pad sectors twistLaws i _ ih
    have he (d : ℕ) (M : Matrix (PowerBasisIndex d m) (PowerBasisIndex d l) ℂ) :
        wordPadBlock d (n+1) m l M =
          (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ wordPadBlock d n m l M).submatrix
            (Fin.consEquiv (n := m+n) (fun _ => Fin d)).symm
            (Fin.consEquiv (n := l+n) (fun _ => Fin d)).symm) := by
      rw [wordPadBlock_succ]
      ext a b
      simp [Matrix.one_apply]
    rw [he, symmetricLaws.appendMap_succ]
    exact h

theorem powerRows_pad (n m l : ℕ) (p) (hp : p ∈ (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom
    m l) :
    ((1 : Matrix (PowerBasisIndex (sectors.d cylinders i) n) (PowerBasisIndex (sectors.d cylinders i) n) ℂ)
      ⊗ₖ p.1,
      symmetricLaws.tensorMap (𝟙 (symmetricLaws.powerObj sectors i n)) p.2) ∈
        (symmetricLaws.powerRows sectors unitorLaws twistLaws i).hom (n,m) (n,l) :=
  symmetricLaws.powerFamily_blockPad sectors unitorLaws twistLaws i n m l p hp


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
