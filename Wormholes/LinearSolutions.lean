module

public import Wormholes.UnitFlip
public import Wormholes.LeftUnitBlock
public import Wormholes.TensoratorEquations

/-!
# Simultaneous solutions of both unit equations and all exchange equations

The solution set for the linear constraints on pairwise unitaries is
compact and nonempty. The remaining finite test can now select only
associativity equations while retaining every linear constraint.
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

/-- All linear constraints, with no truncation of the simple spectrum. -/
def linearSolutions : Set (symmetricLaws.TensoratorMatrices sectors) :=
  { T | (∀ i p z a, (symmetricLaws.unitLEquation sectors unitorLaws i p z a).Holds T) ∧
        (∀ i p z a, (symmetricLaws.unitREquation sectors unitorLaws i p z a).Holds T) ∧
        (∀ i j q z a b, (symmetricLaws.swapEquation sectors twistLaws i j q z a b).Holds T) }

theorem linearSolutions_closed : IsClosed (symmetricLaws.linearSolutions sectors unitorLaws twistLaws) := by
  unfold linearSolutions
  simp only [Set.ofPred_and, Set.ofPred_forall]
  repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
  all_goals exact SectorRepresentatives.MatrixEquation.closed _

theorem linearSolutions_compact : IsCompact (symmetricLaws.linearSolutions sectors unitorLaws twistLaws) := by
  let := sectors.compact_tensorators cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing
  exact (symmetricLaws.linearSolutions_closed sectors unitorLaws twistLaws).isCompact

variable (inv : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
  (disjointUnion.obj A B))
  (h : ∀ A, boundaryOps.comp (boundaryOps.swap spatial.empty A) (boundaryOps.unitL A) = boundaryOps.unitR A)

include inv h in
/-- Unitarity, graded exchange and the prescribed unitors hold simultaneously. -/
theorem linearSolutions_nonempty : (symmetricLaws.linearSolutions sectors unitorLaws twistLaws).Nonempty := by
  obtain ⟨V, hv, hrow⟩ := symmetricLaws.exchanges_prescribed sectors twistLaws inv (symmetricLaws.leftBlock
    sectors unitorLaws)
  have hl : ∀ i p z a, (symmetricLaws.unitLEquation sectors unitorLaws i p z a).Holds (symmetricLaws.family
    sectors V) := by
    intro i p z a
    rw [symmetricLaws.unitLEquation_iff, symmetricLaws.eval_family, hrow]
    exact symmetricLaws.leftBlock_apply sectors unitorLaws i p z a
  have hs := symmetricLaws.exchange_holds sectors twistLaws hv
  exact ⟨symmetricLaws.family sectors V, hl, symmetricLaws.right_of_left sectors twistLaws unitorLaws h _
    hl hs, hs⟩

/-- Only genuine associativity equations, indexed by their coefficients. -/
abbrev AssocTest := {r : symmetricLaws.TensoratorEquation sectors //
  ∃ i j k q z a b c, r = symmetricLaws.assocEquation sectors i j k q z a b c}

def FiniteAssociativity : Prop :=
  ∀ s : Finset (symmetricLaws.AssocTest sectors), ∃ T ∈ symmetricLaws.linearSolutions sectors unitorLaws
    twistLaws, ∀ q ∈ s, q.val.Holds T

theorem coherentTensorators_iff_finite_associativity :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      symmetricLaws.FiniteAssociativity sectors unitorLaws twistLaws := by
  let := sectors.compact_tensorators cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing
  refine Iff.trans ?_ (compact_constraints (fun T => T ∈ symmetricLaws.linearSolutions sectors unitorLaws
    twistLaws)
    (symmetricLaws.linearSolutions_closed sectors unitorLaws twistLaws) (fun q :
      symmetricLaws.AssocTest sectors => q.val.Holds)
    (fun q => q.val.closed))
  constructor
  · rintro ⟨T,hT⟩
    obtain ⟨hl, hr, hs, ha⟩ := (symmetricLaws.mem_coherentTensorators_iff sectors unitorLaws twistLaws T).mp hT
    refine ⟨T, ⟨hl, hr, hs⟩, ?_⟩
    rintro ⟨_,i,j,k,q,z,a,b,c,rfl⟩
    exact ha i j k q z a b c
  · rintro ⟨T, ⟨hl, hr, hs⟩, ha⟩
    exact ⟨T, (symmetricLaws.mem_coherentTensorators_iff sectors unitorLaws twistLaws T).mpr
      ⟨hl, hr, hs, fun i j k q z a b c => ha ⟨_,i,j,k,q,z,a,b,c,rfl⟩⟩⟩

theorem finiteSolvable_iff_finite_associativity :
    symmetricLaws.FiniteCoherence sectors unitorLaws twistLaws ↔ symmetricLaws.FiniteAssociativity sectors
      unitorLaws twistLaws :=
  (symmetricLaws.coherentTensorators_nonempty_iff sectors unitorLaws twistLaws).symm.trans
    (symmetricLaws.coherentTensorators_iff_finite_associativity sectors unitorLaws twistLaws)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
