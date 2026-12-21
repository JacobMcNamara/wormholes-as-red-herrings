module

public import Wormholes.TensoratorEntryAdjoints
public import Wormholes.PairCoordinates
public import Wormholes.CommutationTest
public import Wormholes.TensoratorTests

/-!
# Real coordinates on the common state space of a finite block family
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


open MorphismDiagrams
namespace SectorInsertions
variable {symmetricLaws sectors} {s : Finset (sectors.Index × sectors.Index)}
  (insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s))

/-- Kernel indices at the object chosen to normalize the moments. -/
abbrev IndexAtBase := insertions.diagrams.KernelIndex (insertions.obj insertions.empty)

abbrev form := insertions.matrix.statePairing insertions.test

/-- The formal sum consisting just of the identity index, with coefficient 1. -/
def start : insertions.IndexAtBase →₀ ℝ := Finsupp.single insertions.identityIndex 1

/-- Act by the real or imaginary part of a tensorator entry.
Set the operator to zero on pairs of sectors outside the finite set s. -/
def op (unitorLaws : boundaryOps.UnitorLaws) (entryIndex₁ : symmetricLaws.TensoratorEntryIndex sectors ×
    Bool) : Module.End ℝ (insertions.IndexAtBase →₀ ℝ) :=
  if he : entryIndex₁.1.sectorPair ∈ s then
    MatrixDiagrams.stateOp (((insertions.entryAdjoints unitorLaws entryIndex₁.1 he).coordinate
      entryIndex₁.2).act)
  else 0

theorem form_symm (p q : insertions.IndexAtBase →₀ ℝ) : insertions.form p q = insertions.form q p :=
  insertions.matrix.statePairing_symmetric insertions.test p q

theorem op_symmetric (unitorLaws : boundaryOps.UnitorLaws) (entryIndex₁ : symmetricLaws.TensoratorEntryIndex
    sectors × Bool) (p q : insertions.IndexAtBase →₀ ℝ) :
    insertions.form (insertions.op unitorLaws entryIndex₁ p) q = insertions.form p (insertions.op unitorLaws
      entryIndex₁ q) := by
  unfold op
  split
  · rename_i he
    exact ((insertions.entryAdjoints unitorLaws entryIndex₁.1 he).coordinate entryIndex₁.2).stateOp_symmetric
      insertions.resolution (insertions.resolution insertions.empty) p q
  · simp

def squared (v : (insertions.IndexAtBase →₀ ℝ) × (insertions.IndexAtBase →₀ ℝ)) : ℝ :=
  insertions.form v.1 v.1 + insertions.form v.2 v.2

theorem bothIn_iff (v : (insertions.IndexAtBase →₀ ℝ) × (insertions.IndexAtBase →₀ ℝ)) :
    BothIn (LinearMap.ker insertions.form) v ↔ insertions.squared v = 0 :=
  FormRadical.both_mem_iff_sum insertions.form insertions.form_symm insertions.state_positive v

/-- These tests use only individual states for commutators and only
the identity test for the Gram and monoidal equations. -/
structure Checks (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) : Prop where
  commute : ∀ (entryIndex₁ entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors × Bool),
    entryIndex₁.1.sectorPair ∈ s → entryIndex₂.1.sectorPair ∈ s → ∀ a,
    let v := FormRadical.commuteError (insertions.op unitorLaws entryIndex₁)
      (insertions.op unitorLaws entryIndex₂) a
    insertions.form v v = 0
  gram : ∀ b ∈ s, ∀ c d, insertions.squared (symmetricLaws.gramVec sectors (insertions.op unitorLaws)
    insertions.start b c d) = 0
  coherence : ∀ q : symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws, q.val.sectorPairs ⊆ s →
    insertions.squared (symmetricLaws.coherenceVec sectors (insertions.op unitorLaws) insertions.start q.val) = 0

theorem commute_pairing (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
    (h : insertions.Checks unitorLaws twistLaws)
    (entryIndex₁ entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors × Bool) :
    ∀ p q, insertions.form (insertions.op unitorLaws entryIndex₁ (insertions.op unitorLaws entryIndex₂ p)) q =
      insertions.form (insertions.op unitorLaws entryIndex₂ (insertions.op unitorLaws entryIndex₁ p)) q := by
  by_cases he : entryIndex₁.1.sectorPair ∈ s
  · by_cases hf : entryIndex₂.1.sectorPair ∈ s
    · exact (FormRadical.commute_iff insertions.form insertions.form_symm insertions.state_positive _ _).mpr
        (h.commute entryIndex₁ entryIndex₂ he hf)
    · have h0 : insertions.op unitorLaws entryIndex₂ = 0 := by rw [op, dite_eq_right hf]
      simp [h0]
  · have h0 : insertions.op unitorLaws entryIndex₁ = 0 := by rw [op, dite_eq_right he]
    simp [h0]


end SectorInsertions
end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
