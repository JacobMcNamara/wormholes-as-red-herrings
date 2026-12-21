module

public import Wormholes.UnitExchangeEquations

/-!
# The associativity equation

Each path through a triple product has one internal simple label.
Sum over its vector coordinate. The two sides are compared after the
source associativity matrix has changed the occurrence index. The final
vector coordinate is unchanged.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

abbrev Quadratic := symmetricLaws.TensoratorEntryIndex sectors × symmetricLaws.TensoratorEntryIndex sectors →₀ ℂ

abbrev leftLabel (i j k : sectors.Index) (p : symmetricLaws.LeftPaths sectors i j k) :=
  symmetricLaws.outputSector sectors (symmetricLaws.outputSector sectors i j p.1) k p.2

abbrev rightLabel (i j k : sectors.Index) (q : symmetricLaws.RightPaths sectors i j k) :=
  symmetricLaws.outputSector sectors i (symmetricLaws.outputSector sectors j k q.1) q.2

def leftTerm (i j k : sectors.Index) (q : symmetricLaws.RightPaths sectors i j k) (z : ℕ)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (c : FiberIndex cylinders sectors k)
    (p : symmetricLaws.LeftPaths sectors i j k) : symmetricLaws.Quadratic sectors :=
  if hz : z < sectors.d cylinders (symmetricLaws.leftLabel sectors i j k p) then
    ∑ r : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors i j p.1),
      Finsupp.single
        (symmetricLaws.entryIndex sectors i j p.1 r a b,
          symmetricLaws.entryIndex sectors (symmetricLaws.outputSector sectors i j p.1) k p.2 ⟨z,hz⟩ r c)
        (symmetricLaws.assocMatrix sectors i j k q p)
  else 0

def rightTerm (i j k : sectors.Index) (q : symmetricLaws.RightPaths sectors i j k)
    (z : FiberIndex cylinders sectors (symmetricLaws.rightLabel sectors i j k q))
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (c : FiberIndex cylinders sectors k) : symmetricLaws.Quadratic sectors :=
  ∑ r : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors j k q.1),
    Finsupp.single
      (symmetricLaws.entryIndex sectors j k q.1 r b c, symmetricLaws.entryIndex sectors i
        (symmetricLaws.outputSector sectors j k q.1) q.2 z a r) 1

def assocEquation (i j k : sectors.Index) (q : symmetricLaws.RightPaths sectors i j k)
    (z : FiberIndex cylinders sectors (symmetricLaws.rightLabel sectors i j k q))
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (c : FiberIndex cylinders sectors k) : symmetricLaws.TensoratorEquation sectors where
  linear := 0
  quadratic := (∑ p, symmetricLaws.leftTerm sectors i j k q z.val a b c p) - symmetricLaws.rightTerm sectors
    i j k q z a b c
  target := 0

/-- Evaluation gives exactly the two path amplitudes, with the left one
transported to the right parenthesization. -/
theorem assocEquation_iff (i j k : sectors.Index) (q : symmetricLaws.RightPaths sectors i j k)
    (z : FiberIndex cylinders sectors (symmetricLaws.rightLabel sectors i j k q))
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (c : FiberIndex cylinders sectors k) (tensorators : symmetricLaws.TensoratorMatrices sectors) :
    (symmetricLaws.assocEquation sectors i j k q z a b c).Holds tensorators ↔
      (∑ p : symmetricLaws.LeftPaths sectors i j k, if hz : z.val < sectors.d cylinders
        (symmetricLaws.leftLabel sectors i j k p)
        then ∑ r : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors i j p.1),
          symmetricLaws.assocMatrix sectors i j k q p * ((symmetricLaws.entryIndex sectors i j p.1 r a b).eval
            tensorators *
            (symmetricLaws.entryIndex sectors (symmetricLaws.outputSector sectors i j p.1) k p.2 ⟨z.val,hz⟩
              r c).eval tensorators)
        else 0) =
      ∑ r : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors j k q.1),
        (symmetricLaws.entryIndex sectors j k q.1 r b c).eval tensorators *
        (symmetricLaws.entryIndex sectors i (symmetricLaws.outputSector sectors j k q.1) q.2 z a r).eval
          tensorators := by
  rw [SectorRepresentatives.MatrixEquation.Holds, SectorRepresentatives.MatrixEquation.value_eq_evaluations]
  simp only [assocEquation, map_zero, zero_add, map_sub, map_sum, sub_eq_zero]
  simp [leftTerm, rightTerm, apply_dite, SectorRepresentatives.quadraticEvaluation]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
