module

public import Wormholes.DoubleFront
public import Wormholes.PowerHeadSwap
public import Wormholes.PowerPrefix
public import Wormholes.WordHeadSwap

/-!
# Two leading letters on a tensor power

The one- and two-letter families are the degree shifts of the same
permutation diagrams. Removing the first letter on both sides is the
partial trace, and the first transposition carries the sector sign.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Kronecker Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)

def singleFront :
    MorphismDiagrams.Front (symmetricLaws.powerHSProjector sectors i) (fun n => Fin n →
      Fin (sectors.d cylinders i))
      symmetricLaws ((sectors.rep i).hsProjector cylinders (sectors.minimal i)) (Fin (sectors.d cylinders i)) :=
  (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).reindex (fun n => n + 1)
    (fun n => (Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))).symm)

private theorem twoCons_symm_cons (d n : ℕ) (a : Fin d) (x : Fin (n + 1) → Fin d) :
    (twoCons d n).symm (Fin.cons a x) =
      (a, (Fin.consEquiv (n := n) (fun _ => Fin d)).symm x) := by
  apply (twoCons d n).injective
  rw [Equiv.apply_symm_apply]
  exact congrArg (Fin.cons (α := fun _ => Fin d) a)
    ((Fin.consEquiv (n := n) (fun _ => Fin d)).apply_symm_apply x).symm

private theorem close_twoCons (d m n : ℕ)
    (M : Matrix (Fin d × Fin d × (Fin m → Fin d)) (Fin d × Fin d × (Fin n → Fin d)) ℂ) :
    (Matrix.of fun a b => ∑ c : Fin d,
      (M.submatrix (twoCons d m).symm (twoCons d n).symm) (Fin.cons c a) (Fin.cons c b)) =
      (matrixPartialTraceLeft (Fin d × (Fin n → Fin d)) (Fin d × (Fin m → Fin d)) (Fin d) M).submatrix
        (Fin.consEquiv (n := m) (fun _ => Fin d)).symm
        (Fin.consEquiv (n := n) (fun _ => Fin d)).symm := by
  ext a b
  simp only [Matrix.of_apply, Matrix.submatrix_apply, twoCons_symm_cons, matrixPartialTraceLeft_apply]

set_option maxHeartbeats 700000 in
def doublePower : MorphismDiagrams.DoubleFront symmetricLaws ((sectors.rep i).hsProjector cylinders
    (sectors.minimal i))
    (Fin (sectors.d cylinders i)) (symmetricLaws.singleFront sectors twistLaws i)
      (symmetricLaws.sign twistLaws sectors i) where
  system := (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).reindex (fun n => n + 2)
    (fun n => (twoCons (sectors.d cylinders i) n).symm)
  pad := by
    intro m n p hp
    have h := symmetricLaws.powerFamilyDiagrams_pad sectors twistLaws i (m := m+1) (n := n+1)
      (p.1.submatrix (Fin.consEquiv (n := m) (fun _ => Fin (sectors.d cylinders i))).symm
        (Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))).symm, p.2) hp
    rw [← prefixOne_fin] at h
    exact h
  close := by
    intro m n p hp
    have h := symmetricLaws.powerFamilyDiagrams_close sectors twistLaws i (m := m+1) (n := n+1)
      (p.1.submatrix (twoCons (sectors.d cylinders i) m).symm (twoCons (sectors.d cylinders i) n).symm, p.2) hp
    rw [close_twoCons] at h
    exact h
  swap := by
    intro n
    change (((symmetricLaws.sign twistLaws sectors i • matrixHeadSwap (Fin (sectors.d cylinders i))
      (Fin (sectors.d cylinders i))
        (Fin n → Fin (sectors.d cylinders i))).submatrix (twoCons (sectors.d cylinders i) n).symm
          (twoCons (sectors.d cylinders i) n).symm),
        (symmetricLaws.headSwap ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
          ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
          (symmetricLaws.powerHSProjector sectors i n)).hom) ∈ (symmetricLaws.powerFamilyDiagrams sectors
            twistLaws i).hom (n+2) (n+2)
    unfold powerFamilyDiagrams
    rw [MorphismDiagrams.family_diag]
    exact Submodule.subset_span ⟨Equiv.swap 0 1, Prod.ext
      (gradedWord_headSwap_back _ (symmetricLaws.sign_sq twistLaws sectors i) _ n)
        (symmetricLaws.powerAction_headSwap sectors i n)⟩

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
