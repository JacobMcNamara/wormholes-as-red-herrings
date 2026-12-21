module

public import Wormholes.LinearSolutions

/-!
# An exact gap criterion for associativity

The sum of squared residuals for any finite collection of associativity
equations attains its minimum among families satisfying all unit and
exchange equations. Arbitrarily small residuals suffice. Failure gives
a positive uniform lower bound already for a finite collection.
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

/-- The sum of squared errors in a finite family of associativity equations. -/
def associativityErrorSq (s : Finset (symmetricLaws.AssocTest sectors)) (tensorators :
    symmetricLaws.TensoratorMatrices sectors) : ℝ :=
  ∑ q ∈ s, ‖q.val.value tensorators - q.val.target‖ ^ 2

theorem associativityErrorSq_continuous (s : Finset (symmetricLaws.AssocTest sectors)) :
    Continuous (symmetricLaws.associativityErrorSq sectors s) :=
  continuous_finsetSum _ fun q _ => ((q.val.continuous_value.sub continuous_const).norm).pow 2

theorem associativityErrorSq_nonneg (s : Finset (symmetricLaws.AssocTest sectors)) (tensorators :
    symmetricLaws.TensoratorMatrices sectors) :
    0 ≤ symmetricLaws.associativityErrorSq sectors s tensorators :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem associativityErrorSq_zero (s : Finset (symmetricLaws.AssocTest sectors)) (tensorators :
    symmetricLaws.TensoratorMatrices sectors) :
    symmetricLaws.associativityErrorSq sectors s tensorators = 0 ↔ ∀ q ∈ s, q.val.Holds tensorators := by
  unfold associativityErrorSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, SectorRepresentatives.MatrixEquation.Holds]

variable (inv : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
  (disjointUnion.obj A B))
  (h : ∀ A, boundaryOps.comp (boundaryOps.swap spatial.empty A) (boundaryOps.unitL A) = boundaryOps.unitR A)

include inv h in
theorem associativityErrorSq_min (s : Finset (symmetricLaws.AssocTest sectors)) :
    ∃ T ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws, ∀ V ∈ symmetricLaws.linearSolutions
      sectors unitorLaws twistLaws,
      symmetricLaws.associativityErrorSq sectors s T ≤ symmetricLaws.associativityErrorSq sectors s V :=
  (symmetricLaws.linearSolutions_compact sectors unitorLaws twistLaws).exists_isMinOn
    (symmetricLaws.linearSolutions_nonempty sectors unitorLaws twistLaws inv h)
      (symmetricLaws.associativityErrorSq_continuous sectors s).continuousOn

include inv h in
theorem coherentTensorators_iff_approximate :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
    ∀ (s : Finset (symmetricLaws.AssocTest sectors)) (ε : ℝ), 0 < ε →
      ∃ T ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws, symmetricLaws.associativityErrorSq
        sectors s T < ε := by
  rw [symmetricLaws.coherentTensorators_iff_finite_associativity]
  constructor
  · intro hf s ε hε
    obtain ⟨T,ht,he⟩ := hf s
    exact ⟨T,ht,((symmetricLaws.associativityErrorSq_zero sectors s T).mpr he).trans_lt hε⟩
  · intro ha s
    obtain ⟨T,ht,hmin⟩ := symmetricLaws.associativityErrorSq_min sectors unitorLaws twistLaws inv h s
    refine ⟨T,ht,(symmetricLaws.associativityErrorSq_zero sectors s T).mp (le_antisymm ?_
      (symmetricLaws.associativityErrorSq_nonneg sectors s T))⟩
    by_contra! hp
    obtain ⟨V,hv,hv'⟩ := ha s _ hp
    exact hv'.not_ge (hmin V hv)

include inv h in
theorem no_coherentTensorators_iff_gap :
    ¬ (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
    ∃ (s : Finset (symmetricLaws.AssocTest sectors)) (ε : ℝ), 0 < ε ∧
      ∀ T ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws, ε ≤
        symmetricLaws.associativityErrorSq sectors s T := by
  rw [symmetricLaws.coherentTensorators_iff_approximate sectors unitorLaws twistLaws inv h]
  push Not
  rfl

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
