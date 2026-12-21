module

public import Wormholes.IntegralSectorDimensions
public import Wormholes.UnitaryParameters
public import Wormholes.CompactConstraints

/-!
# Compactness of the space of choices of tensorators (9.11)

For each pair μ, ν, fix coordinates in the Hilbert spaces on
the two sides of (9.11). After the dimensions have been shown
to be integers the possible unitary matrices form a nonempty
compact space. Linear and quadratic equations in the entries give
closed conditions on the product of these spaces. It suffices
to solve each finite set of equations simultaneously. The proof
of `coherentTensorators_nonempty` in TensoratorExistence applies
this reduction to the unit, associativity and symmetry equations.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {traceFolds : bordisms.TraceFolds} {partitionFunction : PartitionFunction reflection}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup)

namespace SectorRepresentatives
variable {disjointUnion : bordisms.TensorData} (partialComposition : disjointUnion.PartialComposition)
  (hL : partialComposition.Gluing)


abbrev UnitaryTensorator (b : sectors.Index × sectors.Index) :=
  ↥(unitaryParameters (EuclideanSpace ℂ (sectors.InputIndex cylinders b.1 b.2))
    (EuclideanSpace ℂ (sectors.OutputIndex cylinders partialComposition hL b.1 b.2)))

abbrev Tensorators := ∀ b, sectors.UnitaryTensorator cylinders partialComposition hL b

def initialTensorators (h : sectors.IntegralSectorDimensions cylinders) : sectors.Tensorators cylinders
    partialComposition hL :=
  fun b => ⟨_, sectors.pairwiseUnitary cylinders partialComposition hL h b.1 b.2, rfl⟩

theorem compact_tensorators : CompactSpace (sectors.Tensorators cylinders partialComposition
    hL) := by infer_instance

/-- Indices of a matrix entry of φ^𝒵_{μν} in (9.11).
`eval tensorators₁` gives its value for a family T of tensorators.
`sectorPair` is (μ,ν). A column is a pair of basis indices in ℂ^{d_μ}
and ℂ^{d_ν}. A row specifies a basis vector in 𝒱^ρ_{μν} for some ρ
and a basis index in ℂ^{d_ρ}. -/
structure TensoratorEntryIndex where
  sectorPair : sectors.Index × sectors.Index
  row : sectors.OutputIndex cylinders partialComposition hL sectorPair.1 sectorPair.2
  col : sectors.InputIndex cylinders sectorPair.1 sectorPair.2

/-- A scalar equation of degree at most two in the entries of the
tensorators. Unit and exchange equations have degree one and the
associativity equations have degree two. -/
structure MatrixEquation where
  linear : sectors.TensoratorEntryIndex cylinders partialComposition hL →₀ ℂ
  quadratic : sectors.TensoratorEntryIndex cylinders partialComposition hL × sectors.TensoratorEntryIndex
    cylinders partialComposition hL →₀ ℂ
  target : ℂ

variable {sectors cylinders partialComposition hL}

def TensoratorEntryIndex.eval (c : sectors.TensoratorEntryIndex cylinders partialComposition hL)
    (tensorators₁ : sectors.Tensorators cylinders partialComposition hL) : ℂ :=
  inner ℂ (EuclideanSpace.single c.row 1)
    ((tensorators₁ c.sectorPair).val (EuclideanSpace.single c.col 1))

theorem TensoratorEntryIndex.continuous (c : sectors.TensoratorEntryIndex cylinders partialComposition hL) :
    Continuous c.eval := by
  unfold TensoratorEntryIndex.eval
  exact continuous_const.inner
    ((continuous_subtype_val.comp (continuous_apply _)).clm_apply continuous_const)

namespace MatrixEquation

variable (q : sectors.MatrixEquation cylinders partialComposition hL)

def value (tensorators₁ : sectors.Tensorators cylinders partialComposition hL) : ℂ :=
  q.linear.sum (fun c a => a * c.eval tensorators₁) +
    q.quadratic.sum (fun c a => a * c.1.eval tensorators₁ * c.2.eval tensorators₁)

theorem continuous_value : Continuous q.value := by
  unfold value Finsupp.sum
  exact (continuous_finsetSum _ fun i _ => continuous_const.mul i.continuous).add
    (continuous_finsetSum _ fun i _ =>
      (continuous_const.mul i.1.continuous).mul i.2.continuous)

def Holds (tensorators₁ : sectors.Tensorators cylinders partialComposition hL) : Prop := q.value tensorators₁ =
    q.target

theorem closed : IsClosed {T | q.Holds T} := isClosed_eq q.continuous_value continuous_const

/-- All ordered pairs used in this one equation. -/
def sectorPairs : Finset (sectors.Index × sectors.Index) :=
  q.linear.support.image TensoratorEntryIndex.sectorPair ∪ q.quadratic.support.image (fun p => p.1.sectorPair) ∪
    q.quadratic.support.image (fun p => p.2.sectorPair)

theorem value_congr {tensorators₁ tensorators₁' : sectors.Tensorators cylinders partialComposition hL}
    (h : ∀ b ∈ q.sectorPairs, tensorators₁ b = tensorators₁' b) : q.value tensorators₁ =
      q.value tensorators₁' := by
  have he (c : sectors.TensoratorEntryIndex cylinders partialComposition hL)
    (hc : c.sectorPair ∈ q.sectorPairs) : c.eval tensorators₁ = c.eval tensorators₁' := by
    unfold TensoratorEntryIndex.eval
    rw [h _ hc]
  unfold value Finsupp.sum
  congr 1
  · refine Finset.sum_congr rfl fun c hc => ?_
    dsimp only
    rw [he c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)))]
  · refine Finset.sum_congr rfl fun c hc => ?_
    dsimp only
    rw [he c.1 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))),
      he c.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))]

end MatrixEquation

theorem tensorators_iff_finite {I : Type*} (q : I → sectors.MatrixEquation cylinders partialComposition hL) :
    (∃ T, ∀ i, (q i).Holds T) ↔
      ∀ s : Finset I, ∃ T, ∀ i ∈ s, (q i).Holds T := by
  simpa only [true_and] using
    compact_constraints (X := sectors.Tensorators cylinders partialComposition hL) (fun _ => True)
      (by simp)
      (fun i => (q i).Holds) (fun i => (q i).closed)

/-- Only the finitely many blocks occurring in the selected equations
need be varied. Outside them the coordinate identification suffices. -/
theorem tensorators_iff_finite_sectorPairs (h : sectors.IntegralSectorDimensions cylinders)
    {I : Type*} (q : I → sectors.MatrixEquation cylinders partialComposition hL) :
    (∃ T, ∀ i, (q i).Holds T) ↔
      ∀ s : Finset I, ∃ T, (∀ i ∈ s, (q i).Holds T) ∧
        ∀ b ∉ s.biUnion (fun i => (q i).sectorPairs), T b = sectors.initialTensorators cylinders
          partialComposition hL h b := by
  rw [tensorators_iff_finite]
  constructor
  · intro hfin s
    obtain ⟨T, ht⟩ := hfin s
    let J := s.biUnion (fun i => (q i).sectorPairs)
    let tensorators₂ : sectors.Tensorators cylinders partialComposition hL :=
      fun b => if b ∈ J then T b else sectors.initialTensorators cylinders partialComposition hL h b
    refine ⟨tensorators₂, ?_, fun b hb => ite_eq_right hb⟩
    intro i hi
    have he : (q i).value tensorators₂ = (q i).value T := by
      apply MatrixEquation.value_congr
      intro b hb
      exact ite_eq_left (show b ∈ J from Finset.mem_biUnion.mpr ⟨i, hi, hb⟩)
    exact he.trans (ht i hi)
  · intro hfin s
    obtain ⟨T, ht, _⟩ := hfin s
    exact ⟨T, ht⟩

end SectorRepresentatives
end Wormholes.TracePairingData
