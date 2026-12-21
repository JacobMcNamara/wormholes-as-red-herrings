module

public import Wormholes.FullPowers
public import Wormholes.DiagramMoments

/-!
# The zeroth tensor power

At degree zero take the identity matrix and the vector with value
1 on the unique function out of Fin 0. The two equations in
`powerDegreeZero_normalized` are the normalization conditions for
the moment construction.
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

def powerWithDualResolution (n : ℕ) : sectors.Resolution (symmetricLaws.withDual sectors i n) :=
  Classical.choice (sectors.exists_resolution _ _
    (symmetricLaws.prodHSProjector (symmetricLaws.powerHSProjector sectors i n) (symmetricLaws.dualHSProjector
      (sectorHSProjector (cylinders := cylinders) sectors i))).eq)

variable (h : MorphismDiagrams.CrossingLaws symmetricLaws (sectorHSProjector (cylinders :=
  cylinders) sectors i) (symmetricLaws.sign twistLaws sectors i))
  (T : ∀ n, sectors.Resolution (symmetricLaws.powerObj sectors i n))
  (T' : ∀ n, sectors.Resolution (symmetricLaws.withDual sectors i n))

abbrev PowerTest :=
  MatrixTest (joinIx (fun n : ℕ => Fin n → Fin (sectors.d cylinders i))
    (fun n : ℕ => (Fin n → Fin (sectors.d cylinders i)) × Fin (sectors.d cylinders i)))
    (fun j => (MorphismDiagrams.sumRes T T' j).decomposition.Ix cylinders) ((T 0).decomposition.Ix cylinders)

def powerDegreeZero : symmetricLaws.PowerTest sectors i T T' where
  label := .inl 0
  matrix := (1 : Matrix ((T 0).decomposition.Ix cylinders) ((T 0).decomposition.Ix cylinders) ℂ)
  vector := fun _ => 1

theorem powerDegreeZero_normalized :
    (symmetricLaws.powerDegreeZero sectors i T T').matrix * (symmetricLaws.powerDegreeZero sectors i T
      T').matrixᴴ =
      (1 : Matrix ((T 0).decomposition.Ix cylinders) ((T 0).decomposition.Ix cylinders) ℂ) ∧
    star (symmetricLaws.powerDegreeZero sectors i T T').vector ⬝ᵥ (symmetricLaws.powerDegreeZero sectors i
      T T').vector = 1 := by
  constructor
  · exact (show (1 : Matrix ((T 0).decomposition.Ix cylinders) ((T 0).decomposition.Ix cylinders) ℂ) *
      (1 : Matrix ((T 0).decomposition.Ix cylinders) ((T 0).decomposition.Ix cylinders) ℂ)ᴴ = 1 by simp)
  · change star (fun _ : Fin 0 → Fin (sectors.d cylinders i) => (1 : ℂ)) ⬝ᵥ (fun _ => 1) = 1
    simp [dotProduct]

open MatrixDiagrams

private theorem identity_eq {I : Type*} (a b : DecidableEq I) :
    @One.one (Matrix I I ℂ) (@Matrix.one I ℂ a _ _) =
      @One.one (Matrix I I ℂ) (@Matrix.one I ℂ b _ _) := by
  rw [Subsingleton.elim a b]

theorem fullPowers_degreeZero :
    (symmetricLaws.fullPowers sectors twistLaws i h T T').pairing ((T 0).decomposition.Ix cylinders)
      (term (symmetricLaws.powerDegreeZero sectors i T T')) (term (symmetricLaws.powerDegreeZero sectors i
        T T')) = 1 := by
  obtain ⟨ha,hp⟩ := symmetricLaws.powerDegreeZero_normalized sectors i T T'
  refine (symmetricLaws.fullPowers sectors twistLaws i h T T').pairing_identityIndex (.inl 0)
    (symmetricLaws.powerDegreeZero sectors i T T').matrix (symmetricLaws.powerDegreeZero sectors i T T').vector
      (ha.trans ?_) hp
  exact identity_eq _ _


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
