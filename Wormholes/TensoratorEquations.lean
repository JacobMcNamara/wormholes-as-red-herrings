module

public import Wormholes.AssociativityEquations

/-!
# A coherent family of tensorators (9.11)

The spaces of choices for individual pairs (μ,ν) are compact
unitary groups after fixing a reference unitary. In their product
we impose the left and right unit laws, graded symmetry and
associativity. Each scalar equation cuts out a closed subset.
Thus existence of one coherent family is equivalent to solvability
of every finite subsystem. The number of μ-sectors need not be finite.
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

/-- Exactly the two unit laws, graded symmetry and associativity.
The input and output dimensions, signs and matrix coefficients are
all derived before introducing any unknown unitary. -/
inductive IsCoherenceEquation (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
    (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) :
      symmetricLaws.TensoratorEquation sectors → Prop
  | left (i p z a) : IsCoherenceEquation symmetricLaws sectors unitorLaws twistLaws
      (symmetricLaws.unitLEquation sectors unitorLaws i p z a)
  | right (i p z a) : IsCoherenceEquation symmetricLaws sectors unitorLaws twistLaws
      (symmetricLaws.unitREquation sectors unitorLaws i p z a)
  | exchange (i j q z a b) : IsCoherenceEquation symmetricLaws sectors unitorLaws twistLaws
      (symmetricLaws.swapEquation sectors twistLaws i j q z a b)
  | assoc (i j k q z a b c) : IsCoherenceEquation symmetricLaws sectors unitorLaws twistLaws
      (symmetricLaws.assocEquation sectors i j k q z a b c)

/-- A scalar equation expressing the unit, symmetry or associativity of φ. -/
abbrev CoherenceEquation := { q : symmetricLaws.TensoratorEquation sectors // symmetricLaws.IsCoherenceEquation
    sectors unitorLaws twistLaws q }

/-- All families φ in (9.11) satisfying the four coherence diagrams. -/
def coherentTensorators : Set (symmetricLaws.TensoratorMatrices sectors) :=
  {T | ∀ q : symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws, q.val.Holds T}

theorem coherentTensorators_closed : IsClosed (symmetricLaws.coherentTensorators sectors unitorLaws
    twistLaws) := by
  change IsClosed {tensorators : symmetricLaws.TensoratorMatrices sectors | ∀ q :
    symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws, q.val.Holds tensorators}
  rw [Set.ofPred_forall]
  exact isClosed_iInter (fun q => q.val.closed)

theorem coherentTensorators_compact : IsCompact (symmetricLaws.coherentTensorators sectors unitorLaws
    twistLaws) := by
  let := sectors.compact_tensorators cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing
  exact (symmetricLaws.coherentTensorators_closed sectors unitorLaws twistLaws).isCompact

/-- The finite question keeps every unused block at an explicit
coordinate unitary supplied by the integer dimension theorem. -/
def FiniteCoherence : Prop :=
  ∀ s : Finset (symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws), ∃ tensorators :
    symmetricLaws.TensoratorMatrices sectors, (∀ q ∈ s, q.val.Holds tensorators) ∧
    ∀ b ∉ s.biUnion (fun q => q.val.sectorPairs), tensorators b = symmetricLaws.tensorators sectors b

theorem coherentTensorators_nonempty_iff :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      symmetricLaws.FiniteCoherence sectors unitorLaws twistLaws :=
  symmetricLaws.finite_sectorPairs sectors (fun q : symmetricLaws.CoherenceEquation sectors unitorLaws
    twistLaws => q.val)

theorem mem_coherentTensorators_iff (tensorators : symmetricLaws.TensoratorMatrices sectors) :
    tensorators ∈ symmetricLaws.coherentTensorators sectors unitorLaws twistLaws ↔
      (∀ i p z a, (symmetricLaws.unitLEquation sectors unitorLaws i p z a).Holds tensorators) ∧
      (∀ i p z a, (symmetricLaws.unitREquation sectors unitorLaws i p z a).Holds tensorators) ∧
      (∀ i j q z a b, (symmetricLaws.swapEquation sectors twistLaws i j q z a b).Holds tensorators) ∧
      (∀ i j k q z a b c, (symmetricLaws.assocEquation sectors i j k q z a b c).Holds tensorators) := by
  constructor
  · intro h
    exact ⟨fun i p z a => h ⟨_, .left i p z a⟩, fun i p z a => h ⟨_, .right i p z a⟩,
      fun i j q z a b => h ⟨_, .exchange i j q z a b⟩,
      fun i j k q z a b c => h ⟨_, .assoc i j k q z a b c⟩⟩
  · rintro ⟨hl, hr, hs, ha⟩ ⟨q, hq⟩
    cases hq with
    | left => apply hl
    | right => apply hr
    | exchange => apply hs
    | assoc => apply ha

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
