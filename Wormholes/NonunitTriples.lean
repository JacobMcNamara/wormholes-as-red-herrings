module
public import Wormholes.TensoratorAssociativityTests
public import Wormholes.LinearSolutions
public import Wormholes.LocalAssociativity

/-!
# Restricting finite associativity tests to nonunit triples

If every linear solution already associates whenever one input is the unit,
only the other triples need testing. Each finite test changes finitely many
parameter blocks and their transposes relative to any fixed linear solution.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
  SectorRepresentatives bordisms partitionFunction traceFolds)

/-- Associativity coefficients whose three input labels are all nonunit. -/
abbrev NonunitTest := {r : symmetricLaws.TensoratorEquation sectors //
  ∃ i j k q z a b c, i ≠ sectors.unitIndex spatial ∧ j ≠ sectors.unitIndex spatial ∧
    k ≠ sectors.unitIndex spatial ∧
    r = symmetricLaws.assocEquation sectors i j k q z a b c}

/-- Finite nonunit associativity with every linear constraint retained. -/
def FiniteNonunit (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) : Prop :=
  ∀ s : Finset (symmetricLaws.NonunitTest sectors), ∃ T ∈ symmetricLaws.linearSolutions sectors unitorLaws
    twistLaws, ∀ q ∈ s, q.val.Holds T

/-- Forget the restrictions on the three labels. -/
def nonunitToAssoc (q : symmetricLaws.NonunitTest sectors) : symmetricLaws.AssocTest sectors :=
  ⟨q.val, by
    obtain ⟨i,j,k,p,z,a,b,c,_,_,_,he⟩ := q.property
    exact ⟨i,j,k,p,z,a,b,c,he⟩⟩

/-- Compactness reduces all coherence equations to finite nonunit tests, once
associativity involving a unit is known for every linear solution. -/
theorem coherentTensorators_iff_finite_nonunit_of_unit (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
    (h : ∀ T ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws, ∀ i j k,
      (i = sectors.unitIndex spatial ∨ j = sectors.unitIndex spatial ∨ k = sectors.unitIndex spatial) →
        symmetricLaws.Associates sectors T i j k) :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      symmetricLaws.FiniteNonunit sectors unitorLaws twistLaws := by
  let := sectors.compact_tensorators cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing
  refine Iff.trans ?_ (compact_constraints (fun T => T ∈ symmetricLaws.linearSolutions sectors unitorLaws
    twistLaws)
    (symmetricLaws.linearSolutions_closed sectors unitorLaws twistLaws) (fun q :
      symmetricLaws.NonunitTest sectors => q.val.Holds)
    (fun q => q.val.closed))
  constructor
  · rintro ⟨T,hT⟩
    obtain ⟨hl,hr,hs,ha⟩ := (symmetricLaws.mem_coherentTensorators_iff sectors unitorLaws twistLaws T).mp hT
    refine ⟨T, ⟨hl,hr,hs⟩, ?_⟩
    rintro ⟨_,i,j,k,q,z,a,b,c,_,_,_,rfl⟩
    exact ha i j k q z a b c
  · rintro ⟨T,hT,ha⟩
    refine ⟨T, (symmetricLaws.mem_coherentTensorators_iff sectors unitorLaws twistLaws T).mpr
      ⟨hT.1,hT.2.1,hT.2.2,?_⟩⟩
    intro i j k q z a b c
    by_cases hi : i = sectors.unitIndex spatial
    · exact (symmetricLaws.associates_iff sectors T i j k).mp (h T hT i j k (Or.inl hi)) q z a b c
    by_cases hj : j = sectors.unitIndex spatial
    · exact (symmetricLaws.associates_iff sectors T i j k).mp (h T hT i j k (Or.inr (Or.inl hj))) q z a b c
    by_cases hk : k = sectors.unitIndex spatial
    · exact (symmetricLaws.associates_iff sectors T i j k).mp (h T hT i j k (Or.inr (Or.inr hk))) q z a b c
    exact ha ⟨_,i,j,k,q,z,a,b,c,hi,hj,hk,rfl⟩

/-- All blocks used by the selected nonunit equations, together with reverses. -/
def nonunitSectorPairs (s : Finset (symmetricLaws.NonunitTest sectors)) :
    Finset (sectors.Index × sectors.Index) :=
  let b := s.biUnion (fun q => q.val.sectorPairs)
  b ∪ b.image Prod.swap

theorem nonunitSectorPairs_eq (s : Finset (symmetricLaws.NonunitTest sectors)) :
    symmetricLaws.nonunitSectorPairs sectors s = symmetricLaws.localSectorPairs sectors (s.image
      (symmetricLaws.nonunitToAssoc sectors)) := by
  simp only [nonunitSectorPairs, localSectorPairs, Finset.image_biUnion, nonunitToAssoc]

/-- Nonunit finite tests can be solved by changing only their blocks and
transposes, while every unused block remains a specified linear solution. -/
theorem local_nonunit (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
    (tensorators₀ : symmetricLaws.TensoratorMatrices sectors)
      (h₀ : tensorators₀ ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws) :
    symmetricLaws.FiniteNonunit sectors unitorLaws twistLaws ↔
      ∀ s : Finset (symmetricLaws.NonunitTest sectors), ∃ T ∈ symmetricLaws.linearSolutions sectors unitorLaws
        twistLaws,
        (∀ q ∈ s, q.val.Holds T) ∧ ∀ ij ∉ symmetricLaws.nonunitSectorPairs sectors s, T ij =
          tensorators₀ ij := by
  constructor
  · intro h s
    obtain ⟨T,hT,hs⟩ := h s
    have hb (ij : sectors.Index × sectors.Index) :
        ij.swap ∈ symmetricLaws.nonunitSectorPairs sectors s ↔ ij ∈ symmetricLaws.nonunitSectorPairs sectors
          s := by
      rw [symmetricLaws.nonunitSectorPairs_eq sectors]
      exact symmetricLaws.mem_localSectorPairs_swap sectors _ ij
    let tensorators : symmetricLaws.TensoratorMatrices sectors := fun ij =>
      if ij ∈ symmetricLaws.nonunitSectorPairs sectors s then T ij else tensorators₀ ij
    refine ⟨tensorators, symmetricLaws.linearSolutions_patch sectors unitorLaws twistLaws _ hb T tensorators₀
      hT h₀,
      ?_, fun ij hij => ite_eq_right hij⟩
    intro q hq
    have hv : q.val.value tensorators = q.val.value T := by
      apply SectorRepresentatives.MatrixEquation.value_congr
      intro ij hij
      exact ite_eq_left (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q,hq,hij⟩))
    exact hv.trans (hs q hq)
  · intro h s
    obtain ⟨T,hT,hs,_⟩ := h s
    exact ⟨T,hT,hs⟩

/-- The compactness equivalence in its finite-block form. -/
theorem coherentTensorators_iff_local_nonunit_of_unit (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
    (h : ∀ T ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws, ∀ i j k,
      (i = sectors.unitIndex spatial ∨ j = sectors.unitIndex spatial ∨ k = sectors.unitIndex spatial) →
        symmetricLaws.Associates sectors T i j k)
    (tensorators₀ : symmetricLaws.TensoratorMatrices sectors)
      (h₀ : tensorators₀ ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws) :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      ∀ s : Finset (symmetricLaws.NonunitTest sectors), ∃ T ∈ symmetricLaws.linearSolutions sectors unitorLaws
        twistLaws,
        (∀ q ∈ s, q.val.Holds T) ∧ ∀ ij ∉ symmetricLaws.nonunitSectorPairs sectors s, T ij = tensorators₀ ij :=
  (symmetricLaws.coherentTensorators_iff_finite_nonunit_of_unit sectors unitorLaws twistLaws h).trans
    (symmetricLaws.local_nonunit sectors unitorLaws twistLaws tensorators₀ h₀)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
