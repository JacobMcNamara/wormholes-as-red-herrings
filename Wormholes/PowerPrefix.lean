module

public import Wormholes.MorphismReindex
public import Wormholes.MorphismRegroup
public import Wormholes.PrefixKernel
public import Wormholes.PowerFamily

/-!
# Adding one positive factor to all powers of one sector

The extended family simply repeats degree n+1, splitting off its first
letter on the matrix side. This uses the full permutation group in
each degree, including transpositions exchanging the added letter.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)

def prefixDegree : ℕ ⊕ ℕ → ℕ
  | .inl n => n
  | .inr n => n+1

abbrev prefixBasisIndex (d : ℕ) :=
  joinIx (fun n : ℕ => Fin n → Fin d) (fun n : ℕ => Fin d × (Fin n → Fin d))

def prefixEquiv (d : ℕ) : ∀ j, (Fin (prefixDegree j) → Fin d) ≃ prefixBasisIndex d j
  | .inl _ => Equiv.refl _
  | .inr n => (Fin.consEquiv (n := n) (fun _ => Fin d)).symm

theorem close_cons (d m n : ℕ)
    (M : Matrix (Fin d × (Fin m → Fin d)) (Fin d × (Fin n → Fin d)) ℂ) :
    (Matrix.of fun a b => ∑ c : Fin d,
      (M.submatrix (Fin.consEquiv (n := m) (fun _ => Fin d)).symm
        (Fin.consEquiv (n := n) (fun _ => Fin d)).symm) (Fin.cons c a) (Fin.cons c b)) =
      matrixPartialTraceLeft (Fin n → Fin d) (Fin m → Fin d) (Fin d) M := by
  ext a b
  rw [Matrix.of_apply, matrixPartialTraceLeft_apply]
  apply Finset.sum_congr rfl
  intro c _
  exact congrArg₂ M
    ((Fin.consEquiv (n := m) (fun _ => Fin d)).symm_apply_apply (c,a))
    ((Fin.consEquiv (n := n) (fun _ => Fin d)).symm_apply_apply (c,b))

def prefixOne (B : Type) : Matrix B B ℂ := 1

theorem prefixOne_fin (d : ℕ) : prefixOne (Fin d) = 1 := by
  ext
  simp [prefixOne, Matrix.one_apply]

set_option maxHeartbeats 700000 in
def powerPrefix : (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).Prefix symmetricLaws
    ((sectors.rep i).hsProjector cylinders (sectors.minimal i)) (Fin (sectors.d cylinders i)) where
  system := ((symmetricLaws.powerFamilyDiagrams sectors twistLaws i).reindex prefixDegree
    (prefixEquiv (sectors.d cylinders i))).regroup
  base m n := by
    apply Submodule.ext
    intro p
    rfl
  pad := by
    intro m n p hp
    have h := symmetricLaws.powerFamilyDiagrams_pad sectors twistLaws i p hp
    rw [← prefixOne_fin] at h
    exact h
  close := by
    intro m n p hp
    have he := symmetricLaws.powerFamilyDiagrams_close sectors twistLaws i (m := m) (n := n)
      (p.1.submatrix (Fin.consEquiv (n := m) (fun _ => Fin (sectors.d cylinders i))).symm
        (Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))).symm, p.2) hp
    rw [close_cons] at he
    exact he


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
