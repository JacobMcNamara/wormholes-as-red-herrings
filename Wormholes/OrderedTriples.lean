module
public import Wormholes.NonunitTriples

/-!
# Associativity tests with a minimal first label

Reversal and a two-premise cyclic implication recover all triples from the
ones with a minimal first label. The supplied order is used explicitly,
without replacing any ambient decidable-equality instance.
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

/-- Nonunit associativity coefficients with a minimal first label. -/
abbrev OrderedTest (ord : LinearOrder sectors.Index) := {r : symmetricLaws.TensoratorEquation sectors //
  ∃ i j k q z a b c, i ≠ sectors.unitIndex spatial ∧ j ≠ sectors.unitIndex spatial ∧
    k ≠ sectors.unitIndex spatial ∧
    ord.le i j ∧ ord.le i k ∧ r = symmetricLaws.assocEquation sectors i j k q z a b c}

/-- Finite ordered tests, retaining every unit and exchange constraint. -/
def FiniteOrdered (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
    (ord : LinearOrder sectors.Index) : Prop :=
  ∀ s : Finset (symmetricLaws.OrderedTest sectors ord),
    ∃ T ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws, ∀ q ∈ s, q.val.Holds T

/-- Forget the restrictions on the labels. -/
def orderedToAssoc (ord : LinearOrder sectors.Index) (q : symmetricLaws.OrderedTest sectors ord) :
    symmetricLaws.AssocTest sectors :=
  ⟨q.val, by
    obtain ⟨i,j,k,p,z,a,b,c,_,_,_,_,_,he⟩ := q.property
    exact ⟨i,j,k,p,z,a,b,c,he⟩⟩

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
  (ord : LinearOrder sectors.Index)
  (hunit : ∀ T ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws, ∀ i j k,
    (i = sectors.unitIndex spatial ∨ j = sectors.unitIndex spatial ∨ k = sectors.unitIndex spatial) →
      symmetricLaws.Associates sectors T i j k)
  (hcycle : ∀ T ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws, ∀ i j k,
    symmetricLaws.Associates sectors T i j k → symmetricLaws.Associates sectors T j k i →
      symmetricLaws.Associates sectors T k i j)
  (hrev : ∀ T ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws, ∀ i j k,
    symmetricLaws.Associates sectors T i j k → symmetricLaws.Associates sectors T k j i)

include hunit hcycle hrev in
/-- The ordering reduction on a single linear solution. -/
theorem associates_of_ordered (tensorators₁ : symmetricLaws.TensoratorMatrices sectors)
    (hT : tensorators₁ ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws)
    (ha : ∀ q : symmetricLaws.OrderedTest sectors ord, q.val.Holds tensorators₁) (i j k : sectors.Index) :
    symmetricLaws.Associates sectors tensorators₁ i j k := by
  have hmin (i j k : sectors.Index) (hij : ord.le i j) (hik : ord.le i k) :
      symmetricLaws.Associates sectors tensorators₁ i j k := by
    by_cases hi : i = sectors.unitIndex spatial
    · exact hunit tensorators₁ hT i j k (Or.inl hi)
    by_cases hj : j = sectors.unitIndex spatial
    · exact hunit tensorators₁ hT i j k (Or.inr (Or.inl hj))
    by_cases hk : k = sectors.unitIndex spatial
    · exact hunit tensorators₁ hT i j k (Or.inr (Or.inr hk))
    apply (symmetricLaws.associates_iff sectors tensorators₁ i j k).mpr
    intro q z a b c
    exact ha ⟨_,i,j,k,q,z,a,b,c,hi,hj,hk,hij,hik,rfl⟩
  by_cases hij : ord.le i j
  · by_cases hik : ord.le i k
    · exact hmin i j k hij hik
    · have hki : ord.le k i := (@le_total _ ord k i).resolve_right hik
      have hkj : ord.le k j := @le_trans _ ord.toPreorder _ _ _ hki hij
      exact hrev tensorators₁ hT k j i (hmin k j i hkj hki)
  · have hji : ord.le j i := (@le_total _ ord j i).resolve_right hij
    by_cases hjk : ord.le j k
    · exact hcycle tensorators₁ hT j k i (hmin j k i hjk hji)
        (hrev tensorators₁ hT j i k (hmin j i k hji hjk))
    · have hkj : ord.le k j := (@le_total _ ord k j).resolve_right hjk
      have hki : ord.le k i := @le_trans _ ord.toPreorder _ _ _ hkj hji
      exact hrev tensorators₁ hT k j i (hmin k j i hkj hki)

include hunit hcycle hrev in
/-- Compactness leaves only finite nonunit tests with a minimal first label. -/
theorem coherentTensorators_iff_finite_ordered_of_symmetry :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      symmetricLaws.FiniteOrdered sectors unitorLaws twistLaws ord := by
  let := sectors.compact_tensorators cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing
  refine Iff.trans ?_ (compact_constraints (fun T => T ∈ symmetricLaws.linearSolutions sectors unitorLaws
    twistLaws)
    (symmetricLaws.linearSolutions_closed sectors unitorLaws twistLaws) (fun q :
      symmetricLaws.OrderedTest sectors ord => q.val.Holds)
    (fun q => q.val.closed))
  constructor
  · rintro ⟨T,hT⟩
    obtain ⟨hl,hr,hs,ha⟩ := (symmetricLaws.mem_coherentTensorators_iff sectors unitorLaws twistLaws T).mp hT
    refine ⟨T, ⟨hl,hr,hs⟩, ?_⟩
    rintro ⟨_,i,j,k,q,z,a,b,c,_,_,_,_,_,rfl⟩
    exact ha i j k q z a b c
  · rintro ⟨T,hT,ha⟩
    refine ⟨T, (symmetricLaws.mem_coherentTensorators_iff sectors unitorLaws twistLaws T).mpr
      ⟨hT.1,hT.2.1,hT.2.2,?_⟩⟩
    intro i j k
    exact (symmetricLaws.associates_iff sectors T i j k).mp
      (symmetricLaws.associates_of_ordered sectors unitorLaws twistLaws ord hunit hcycle hrev T hT ha i j k)

/-- Blocks used in the ordered tests, together with their transposes. -/
def orderedSectorPairs (s : Finset (symmetricLaws.OrderedTest sectors ord)) :
    Finset (sectors.Index × sectors.Index) := by
  classical
  letI : DecidableEq sectors.Index := Classical.decEq _
  let b := s.biUnion (fun q => q.val.sectorPairs)
  exact b ∪ b.image Prod.swap

theorem orderedSectorPairs_eq (s : Finset (symmetricLaws.OrderedTest sectors ord)) :
    symmetricLaws.orderedSectorPairs sectors ord s = symmetricLaws.localSectorPairs sectors (s.image
      (symmetricLaws.orderedToAssoc sectors ord)) := by
  classical
  let : DecidableEq sectors.Index := Classical.decEq _
  simp only [orderedSectorPairs, localSectorPairs, Finset.image_biUnion, orderedToAssoc]

/-- Every finite ordered test may keep a fixed linear solution at all unused blocks. -/
theorem local_ordered (tensorators₁₀ : symmetricLaws.TensoratorMatrices sectors)
    (h₀ : tensorators₁₀ ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws) :
    symmetricLaws.FiniteOrdered sectors unitorLaws twistLaws ord ↔
      ∀ s : Finset (symmetricLaws.OrderedTest sectors ord), ∃ T ∈ symmetricLaws.linearSolutions sectors
        unitorLaws twistLaws,
        (∀ q ∈ s, q.val.Holds T) ∧ ∀ ij ∉ symmetricLaws.orderedSectorPairs sectors ord s, T ij =
          tensorators₁₀ ij := by
  classical
  let : DecidableEq sectors.Index := Classical.decEq _
  constructor
  · intro h s
    obtain ⟨T,hT,hs⟩ := h s
    have hb (ij : sectors.Index × sectors.Index) :
        ij.swap ∈ symmetricLaws.orderedSectorPairs sectors ord s ↔ ij ∈ symmetricLaws.orderedSectorPairs
          sectors ord s := by
      rw [symmetricLaws.orderedSectorPairs_eq sectors]
      exact symmetricLaws.mem_localSectorPairs_swap sectors _ ij
    let tensorators₂ : symmetricLaws.TensoratorMatrices sectors := fun ij =>
      if ij ∈ symmetricLaws.orderedSectorPairs sectors ord s then T ij else tensorators₁₀ ij
    refine ⟨tensorators₂, symmetricLaws.linearSolutions_patch sectors unitorLaws twistLaws _ hb T tensorators₁₀
      hT h₀,
      ?_, fun ij hij => ite_eq_right hij⟩
    intro q hq
    have hv : q.val.value tensorators₂ = q.val.value T := by
      apply SectorRepresentatives.MatrixEquation.value_congr
      intro ij hij
      exact ite_eq_left (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q,hq,hij⟩))
    exact hv.trans (hs q hq)
  · intro h s
    obtain ⟨T,hT,hs,_⟩ := h s
    exact ⟨T,hT,hs⟩

include hunit hcycle hrev in
/-- The ordered compactness reduction with all unused parameter blocks fixed. -/
theorem coherentTensorators_iff_local_ordered_of_symmetry
    (tensorators₁₀ : symmetricLaws.TensoratorMatrices sectors)
      (h₀ : tensorators₁₀ ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws) :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      ∀ s : Finset (symmetricLaws.OrderedTest sectors ord), ∃ T ∈ symmetricLaws.linearSolutions sectors
        unitorLaws twistLaws,
        (∀ q ∈ s, q.val.Holds T) ∧ ∀ ij ∉ symmetricLaws.orderedSectorPairs sectors ord s, T ij =
          tensorators₁₀ ij :=
  (symmetricLaws.coherentTensorators_iff_finite_ordered_of_symmetry sectors unitorLaws twistLaws ord hunit
    hcycle hrev).trans
    (symmetricLaws.local_ordered sectors unitorLaws twistLaws ord tensorators₁₀ h₀)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
