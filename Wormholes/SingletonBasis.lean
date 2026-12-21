module

public import Wormholes.GradedBasis
public import Wormholes.SectorPhase
public import Wormholes.SwapMatrixTrace

/-!
# A graded coordinate basis and phase rule for one sector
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

namespace BoundaryOps.SymmetricLaws

variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (unitorLaws : boundaryOps.UnitorLaws)
    (twistLaws : boundaryOps.TwistLaws)
  (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C)
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))

open MorphismDiagrams

/-- Coordinate letters in the singleton system form a complete graded basis. -/
theorem singleton_graded (i : sectors.Index) :
    (symmetricLaws.singleSectorInsertions sectors unitorLaws twistLaws tri hi hs hp hh i).GradedBasis
      twistLaws where
  orthonormal := symmetricLaws.singleton_orthonormal sectors unitorLaws twistLaws tri hi hs hp hh i
  single := by
    intro j hj c
    rw [Finset.mem_singleton] at hj
    subst j
    change (symmetricLaws.powerInsertion sectors unitorLaws twistLaws i tri hi
      (symmetricLaws.powerDualityTensorIdentity sectors i hi hh hs) hp hh (Pi.single c 1)).SingleCoord
    intro a z
    change PowerBasisIndex (sectors.d cylinders i) (a.2+1) × PowerBasisIndex (sectors.d cylinders i) a.1 at z
    change ∃ (j : PowerBasisIndex (sectors.d cylinders i) a.2 × PowerBasisIndex (sectors.d cylinders i) a.1)
      (v : ℂ),
      ∀ p, mixedInsertVector (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) a.1 a.2
        (Pi.single c 1) p z = v * p j
    refine ⟨(Fin.tail z.1, z.2),
      symmetricLaws.sign twistLaws sectors i ^ a.1 * (Pi.single c (1 : ℂ) : Fin (sectors.d cylinders i) → ℂ)
        (z.1 0), ?_⟩
    intro p
    rfl
  exchanges := by
    intro j hj l hl c d
    rw [Finset.mem_singleton] at hj hl
    subst j
    subst l
    change (symmetricLaws.powerInsertion sectors unitorLaws twistLaws i tri hi
      (symmetricLaws.powerDualityTensorIdentity sectors i hi hh hs) hp hh (Pi.single c 1)).Exchanges
        (repHSProjector cylinders sectors i)
        (symmetricLaws.powerInsertion sectors unitorLaws twistLaws i tri hi
          (symmetricLaws.powerDualityTensorIdentity sectors i hi hh hs) hp hh (Pi.single d 1))
        (repHSProjector cylinders sectors i) (symmetricLaws.exchangeSign sectors twistLaws i i)
    rw [symmetricLaws.exchangeSign_self]
    exact symmetricLaws.powerInsertion_exchanges sectors unitorLaws twistLaws i tri hi
      (symmetricLaws.powerDualityTensorIdentity sectors i hi hh hs) hp hh c d

/-- The total degree records the sign for commuting a new sector past
the singleton sector. -/
def singleton_rule (i : sectors.Index) :
    (symmetricLaws.singleSectorInsertions sectors unitorLaws twistLaws tri hi hs hp hh i).PhaseRule
      twistLaws where
  value j a := symmetricLaws.exchangeSign sectors twistLaws i j ^ (a.1 + a.2)
  sq j a := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, symmetricLaws.exchangeSign_sq, one_pow]
  preserves j := symmetricLaws.singleton_preserves sectors unitorLaws twistLaws tri hi hs hp hh i
    (symmetricLaws.exchangeSign sectors twistLaws i j) (symmetricLaws.exchangeSign_sq sectors twistLaws i j)
  shift := by
    intro j l hl c a
    rw [Finset.mem_singleton] at hl
    subst l
    exact symmetricLaws.singleton_shift sectors unitorLaws twistLaws tri hi hs hp hh i
      (symmetricLaws.exchangeSign sectors twistLaws i j)
      (Pi.single c 1) a

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
