module

public import Wormholes.PowerRows
public import Wormholes.AppendTrace

/-!
# Closing an arbitrary positive block in the permutation comparison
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

theorem powerFamily_blockClose (n m l : ℕ) (p)
    (hp : p ∈ (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom (m+n) (l+n)) :
    (wordCloseBlock (sectors.d cylinders i) n m l p.1, symmetricLaws.appendTrace sectors unitorLaws i n m l
      p.2) ∈
      (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom m l := by
  induction n with
  | zero =>
    rw [wordCloseBlock_zero, symmetricLaws.appendTrace_zero]
    exact hp
  | succ n ih =>
    rw [wordCloseBlock_succ, symmetricLaws.appendTrace_succ]
    exact ih _ (symmetricLaws.powerFamilyDiagrams_close sectors twistLaws i (m := m+n) (n := l+n) p hp)

theorem powerRows_close (n m l : ℕ) (p)
    (hp : p ∈ (symmetricLaws.powerRows sectors unitorLaws twistLaws i).hom (n,m) (n,l)) :
    (matrixPartialTraceLeft (PowerBasisIndex (sectors.d cylinders i) l)
      (PowerBasisIndex (sectors.d cylinders i) m) (PowerBasisIndex (sectors.d cylinders i) n) p.1,
      symmetricLaws.leftTrace (symmetricLaws.powerHSProjector sectors i l)
        (symmetricLaws.powerHSProjector sectors i m) (symmetricLaws.powerHSProjector sectors i n) p.2) ∈
        (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom m l := by
  have h := symmetricLaws.powerFamily_blockClose sectors unitorLaws twistLaws i n m l _
    ((symmetricLaws.powerRows_mem_iff sectors unitorLaws twistLaws i n n m l p).mp hp)
  simp only [wordCloseBlock, appendTrace, Matrix.submatrix_submatrix,
    Equiv.symm_comp_self, Matrix.submatrix_id_id, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at h
  exact h


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
