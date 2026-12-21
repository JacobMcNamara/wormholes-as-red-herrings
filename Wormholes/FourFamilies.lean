module

public import Wormholes.AveragePaths
public import Wormholes.PhaseAverage
public import Wormholes.BlockPhase

/-!
# Vanishing total residual on four families of unitary blocks

Every family here satisfies all the linear equations. For a triple with
a unit the associativity residual vanishes at each family separately.
For a triple without units each summand picks up either the first or
the second power of the phase. Both powers have mean zero.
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


variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)

theorem phase_families (tensorators : symmetricLaws.TensoratorMatrices sectors)
    (hT : tensorators ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws) :
    ∃ V : Fin 4 → symmetricLaws.TensoratorMatrices sectors, (∀ l, V l ∈ symmetricLaws.linearSolutions sectors
      unitorLaws twistLaws) ∧
      ∀ entryIndex₁ entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors,
        entryIndex₁.sectorPair.1 ≠ sectors.unitIndex spatial → entryIndex₁.sectorPair.2 ≠ sectors.unitIndex
        spatial →
        (∑ l, entryIndex₁.eval (V l) * entryIndex₂.eval (V l)) = 0 := by
  choose V hv he using fun l => symmetricLaws.exists_phase_linear sectors unitorLaws twistLaws tensorators hT
    (phase l) (phase_unit l)
  refine ⟨V,hv,?_⟩
  intro entryIndex₁ entryIndex₂ hi hj
  have h (l : Fin 4) :
      entryIndex₁.eval (V l) * entryIndex₂.eval (V l) =
        phase l * blockPhase spatial sectors (phase l) entryIndex₂.sectorPair.1 entryIndex₂.sectorPair.2 *
          (entryIndex₁.eval tensorators * entryIndex₂.eval tensorators) := by
    rw [he, he, blockPhase, ite_eq_right (not_or.mpr ⟨hi,hj⟩)]
    ring
  simp only [h, ← Finset.sum_mul]
  by_cases hf : entryIndex₂.sectorPair.1 = sectors.unitIndex spatial ∨ entryIndex₂.sectorPair.2 =
    sectors.unitIndex spatial
  · simp only [blockPhase, ite_eq_left hf, mul_one, sum_phase, zero_mul]
  · simp only [blockPhase, ite_eq_right hf, sum_phase_sq, zero_mul]

theorem average_residual (tri : boundaryOps.Triangles)
    (tensorators : symmetricLaws.TensoratorMatrices sectors) (hT : tensorators ∈ symmetricLaws.linearSolutions
      sectors unitorLaws twistLaws) :
    ∃ V : Fin 4 → symmetricLaws.TensoratorMatrices sectors, (∀ l, V l ∈ symmetricLaws.linearSolutions sectors
      unitorLaws twistLaws) ∧
      ∀ q : symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws, (∑ l,
        (q.val.value (V l) - q.val.target)) = 0 := by
  obtain ⟨V,hv,he⟩ := symmetricLaws.phase_families sectors unitorLaws twistLaws tensorators hT
  refine ⟨V,hv,?_⟩
  have ha (q : symmetricLaws.TensoratorEquation sectors) (h : ∀ l, q.Holds (V l)) :
      (∑ l, (q.value (V l) - q.target)) = 0 :=
    Finset.sum_eq_zero (fun l _ => sub_eq_zero.mpr (h l))
  rintro ⟨q,hq⟩
  cases hq with
  | left i p z a => exact ha _ (fun l => (hv l).1 i p z a)
  | right i p z a => exact ha _ (fun l => (hv l).2.1 i p z a)
  | exchange i j q z a b => exact ha _ (fun l => (hv l).2.2 i j q z a b)
  | assoc i j k q z a b c =>
    by_cases h : i = sectors.unitIndex spatial ∨ j = sectors.unitIndex spatial ∨ k = sectors.unitIndex spatial
    · exact ha _ (fun l => (symmetricLaws.associates_iff sectors (V l) i j k).mp
        (symmetricLaws.associates_unit sectors unitorLaws twistLaws tri (V l) (hv l) i j k h) q z a b c)
    · push Not at h
      exact symmetricLaws.sum_nonunit_assoc sectors V he i j k h.1 h.2.1 h.2.2 q z a b c

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
