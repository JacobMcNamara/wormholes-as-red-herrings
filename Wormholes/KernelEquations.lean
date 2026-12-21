module

public import Wormholes.KernelCoherence
public import Wormholes.AssociativityEquations

/-!
# Swap and associativity as kernel identities

Linear extension in the coefficients accounts for repeated slots. For a
quadratic slot the first entry acts on the sample before the second entry.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {symmetricLaws : boundaryOps.SymmetricLaws} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
  {s : Finset (sectors.Index × sectors.Index)} (insertions : symmetricLaws.SectorInsertions sectors
    (symmetricLaws.sectorsInEquations sectors s))

private theorem kernelCoherence_combinations (unitorLaws : boundaryOps.UnitorLaws)
    (E : symmetricLaws.TensoratorEquation sectors) (p q : insertions.IndexAtBase) :
    insertions.kernelCoherence unitorLaws E p q ↔
      Finsupp.linearCombination ℂ (fun entryIndex₁ : symmetricLaws.TensoratorEntryIndex sectors =>
        insertions.overlap ((insertions.pairAt unitorLaws entryIndex₁).forward p) q) E.linear +
      Finsupp.linearCombination ℂ (fun entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors ×
        symmetricLaws.TensoratorEntryIndex sectors =>
        insertions.overlap ((insertions.pairAt unitorLaws entryIndex₂.2).forward ((insertions.pairAt unitorLaws
          entryIndex₂.1).forward p)) q) E.quadratic =
      E.target * insertions.overlap p q := by
  simp only [kernelCoherence, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

/-- The graded swap equation evaluated between arbitrary samples. -/
theorem kernelCoherence_swap_iff (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
    (i j : sectors.Index) (r : symmetricLaws.FusionBasisIndex sectors j i)
    (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors j i r))
      (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
    (p q : insertions.IndexAtBase) :
    insertions.kernelCoherence unitorLaws (symmetricLaws.swapEquation sectors twistLaws i j r z a b) p q ↔
      (∑ l : symmetricLaws.FusionBasisIndex sectors i j, if hz : z.val < sectors.d cylinders
        (symmetricLaws.outputSector sectors i j l) then
        symmetricLaws.swapMatrix sectors i j r l *
          insertions.overlap ((insertions.pairAt unitorLaws (symmetricLaws.entryIndex sectors i j l ⟨z.val,hz⟩
            a b)).forward p) q
        else 0) =
      symmetricLaws.exchangeSign sectors twistLaws i j *
        insertions.overlap ((insertions.pairAt unitorLaws (symmetricLaws.entryIndex sectors j i r z b
          a)).forward p) q := by
  rw [insertions.kernelCoherence_combinations]
  simp only [swapEquation, map_zero, add_zero, map_sub, map_sum, zero_mul, sub_eq_zero]
  simp [swapTerm, apply_dite]

/-- The associativity matrix compares the two orders of intermediate fusion
before taking the overlap with the test sample. -/
theorem kernelCoherence_assoc_iff (unitorLaws : boundaryOps.UnitorLaws)
    (i j k : sectors.Index) (r : symmetricLaws.RightPaths sectors i j k)
    (z : FiberIndex cylinders sectors (symmetricLaws.rightLabel sectors i j k r))
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (c : FiberIndex cylinders sectors k)
    (p q : insertions.IndexAtBase) :
    insertions.kernelCoherence unitorLaws (symmetricLaws.assocEquation sectors i j k r z a b c) p q ↔
      (∑ l : symmetricLaws.LeftPaths sectors i j k, if hz : z.val < sectors.d cylinders
        (symmetricLaws.leftLabel sectors i j k l)
        then ∑ d : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors i j l.1),
          symmetricLaws.assocMatrix sectors i j k r l *
            insertions.overlap ((insertions.pairAt unitorLaws (symmetricLaws.entryIndex sectors
              (symmetricLaws.outputSector sectors i j l.1) k l.2 ⟨z.val,hz⟩ d c)).forward
              ((insertions.pairAt unitorLaws (symmetricLaws.entryIndex sectors i j l.1 d a b)).forward p)) q
        else 0) =
      ∑ d : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors j k r.1),
        insertions.overlap ((insertions.pairAt unitorLaws (symmetricLaws.entryIndex sectors i
          (symmetricLaws.outputSector sectors j k r.1) r.2 z a d)).forward
          ((insertions.pairAt unitorLaws (symmetricLaws.entryIndex sectors j k r.1 d b c)).forward p)) q := by
  rw [insertions.kernelCoherence_combinations]
  simp only [assocEquation, map_zero, zero_add, map_sub, map_sum, zero_mul, sub_eq_zero]
  simp [leftTerm, rightTerm, apply_dite]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions
