module

public import Wormholes.EntryGram
public import Wormholes.LinearSolutions

/-!
# Phase changes preserving the linear tensorator equations

An independent phase for each unordered pair of non-unit labels leaves
the Gram equations, both unitors and the exchange equations unchanged.
In particular one common phase may be used on all non-unit blocks.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)

/-- Keep the unit blocks fixed and multiply all other blocks by the same scalar. -/
def blockPhase (spatial : bordisms.SpatialData) (sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds) (s : ℂ) (i j : sectors.Index) : ℂ :=
  if i = sectors.unitIndex spatial ∨ j = sectors.unitIndex spatial then 1 else s

/-- A symmetric family of unit-modulus scalars fixing the unit blocks
preserves the linear solution set. -/
theorem exists_symmetric_phase_linear (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
    (tensorators : symmetricLaws.TensoratorMatrices sectors) (hT : tensorators ∈ symmetricLaws.linearSolutions
      sectors unitorLaws twistLaws) (ϕ : sectors.Index → sectors.Index → ℂ)
    (hnorm : ∀ i j, star (ϕ i j) * ϕ i j = 1) (hsymm : ∀ i j, ϕ i j = ϕ j i)
    (hunit : ∀ i, ϕ (sectors.unitIndex spatial) i = 1) :
    ∃ V ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws, ∀ entryIndex₁ :
      symmetricLaws.TensoratorEntryIndex sectors,
      entryIndex₁.eval V = ϕ entryIndex₁.sectorPair.1 entryIndex₁.sectorPair.2 * entryIndex₁.eval
        tensorators := by
  have hscale (i j : sectors.Index) (a b : ℂ) :
      star (ϕ i j * a) * (ϕ i j * b) = star a * b := by
    rw [star_mul, mul_assoc, ← mul_assoc (star (ϕ i j)), hnorm, one_mul]
  let entries : symmetricLaws.TensoratorEntryIndex sectors → ℂ := fun entryIndex₁ =>
    ϕ entryIndex₁.sectorPair.1 entryIndex₁.sectorPair.2 * entryIndex₁.eval tensorators
  have hg : symmetricLaws.Gram sectors entries := by
    intro b c d
    simp only [entries, hscale]
    exact symmetricLaws.gram_eval sectors tensorators b c d
  obtain ⟨V, hV⟩ := symmetricLaws.exists_parameters_of_gram sectors entries hg
  have he (i j : sectors.Index) (p : symmetricLaws.FusionBasisIndex sectors i j)
    (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors i j p))
      (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) :
      (symmetricLaws.entryIndex sectors i j p z a b).eval V = ϕ i j * (symmetricLaws.entryIndex sectors i j
        p z a b).eval tensorators :=
    hV _
  refine ⟨V, ⟨?_, ?_, ?_⟩, hV⟩
  · intro i p z a
    rw [symmetricLaws.unitLEquation_iff, he, hunit, one_mul]
    exact (symmetricLaws.unitLEquation_iff sectors unitorLaws i p z a tensorators).mp (hT.1 i p z a)
  · intro i p z a
    rw [symmetricLaws.unitREquation_iff, he, hsymm i (sectors.unitIndex spatial), hunit, one_mul]
    exact (symmetricLaws.unitREquation_iff sectors unitorLaws i p z a tensorators).mp (hT.2.1 i p z a)
  · intro i j q z a b
    have hs := (symmetricLaws.swapEquation_iff sectors twistLaws i j q z a b tensorators).mp (hT.2.2 i j q z a b)
    rw [symmetricLaws.swapEquation_iff, he, hsymm j i, mul_left_comm (symmetricLaws.exchangeSign sectors
      twistLaws i j),
      ← hs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    split
    · rw [he, mul_left_comm]
    · rw [mul_zero]

theorem exists_phase_linear (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
    (tensorators : symmetricLaws.TensoratorMatrices sectors)
    (hT : tensorators ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws) (s : ℂ) (hs : star s * s =
      1) :
    ∃ V ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws, ∀ entryIndex₁ :
      symmetricLaws.TensoratorEntryIndex sectors,
      entryIndex₁.eval V = blockPhase spatial sectors s entryIndex₁.sectorPair.1 entryIndex₁.sectorPair.2 *
        entryIndex₁.eval tensorators := by
  apply symmetricLaws.exists_symmetric_phase_linear sectors unitorLaws twistLaws tensorators hT
    (blockPhase spatial sectors s)
  · intro i j
    unfold blockPhase
    split
    · simp
    · exact hs
  · intro i j
    simp only [blockPhase, or_comm]
  · intro i
    simp [blockPhase]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
