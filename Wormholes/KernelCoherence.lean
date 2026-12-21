module

public import Wormholes.TensoratorEntryPairing

/-!
# Coherence tests from forward kernel equations

Each coherence-vector reading averages two forward kernel expressions.
Adjointness moves the backward expression to the test state, and kernel
commutation puts its quadratic terms in the required order.
-/

@[expose] public noncomputable section
open CategoryTheory Matrix
open scoped Classical Kronecker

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

open ComplexCoordinates MorphismDiagrams

/-- The coherence equation evaluated by forward operations under the kernel. -/
def kernelCoherence (unitorLaws : boundaryOps.UnitorLaws) (E : symmetricLaws.TensoratorEquation sectors)
    (p q : insertions.IndexAtBase) : Prop :=
    ((∑ e ∈ E.linear.support,
      E.linear e * insertions.overlap ((insertions.pairAt unitorLaws e).forward p) q) +
      ∑ r ∈ E.quadratic.support,
        E.quadratic r *
          insertions.overlap ((insertions.pairAt unitorLaws r.2).forward ((insertions.pairAt unitorLaws
            r.1).forward p)) q) =
    E.target * insertions.overlap p q

private theorem sum_weighted_half {ι : Type*} (f : Finset ι) (c x y : ι → ℂ) :
    (∑ i ∈ f, c i * ((x i + y i)/2)) =
      ((∑ i ∈ f, c i * x i) + ∑ i ∈ f, c i * y i)/2 := by
  calc
    _ = ∑ i ∈ f, (c i * x i + c i * y i)/2 := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]

/-- Forward kernel coherence and commutation make the coherence test vector
vanish modulo the radical of the real pairing. -/
theorem squared_coherence (unitorLaws : boundaryOps.UnitorLaws) (E : symmetricLaws.TensoratorEquation sectors)
    (hE : E.sectorPairs ⊆ s)
    (hc : ∀ entryIndex₁ f : symmetricLaws.TensoratorEntryIndex sectors, entryIndex₁.sectorPair ∈ s →
      f.sectorPair ∈ s → ∀ p q : insertions.IndexAtBase,
      insertions.overlap ((insertions.pairAt unitorLaws entryIndex₁).forward ((insertions.pairAt unitorLaws
        f).forward p)) q =
        insertions.overlap ((insertions.pairAt unitorLaws f).forward ((insertions.pairAt unitorLaws
          entryIndex₁).forward p)) q)
    (h : ∀ p q : insertions.IndexAtBase, insertions.kernelCoherence unitorLaws E p q) :
    insertions.squared (symmetricLaws.coherenceVec sectors (insertions.op unitorLaws) insertions.start E) =
      0 := by
  apply (insertions.squared_eq_zero_iff _).mpr
  intro q
  have hlinear (entryIndex₁ : symmetricLaws.TensoratorEntryIndex sectors)
    (he : entryIndex₁ ∈ E.linear.support) : entryIndex₁.sectorPair ∈ s :=
    hE (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)))
  have hquad₁ (entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors × symmetricLaws.TensoratorEntryIndex
    sectors) (hr : entryIndex₂ ∈ E.quadratic.support) : entryIndex₂.1.sectorPair ∈ s :=
    hE (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr)))
  have hquad₂ (entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors × symmetricLaws.TensoratorEntryIndex
    sectors) (hr : entryIndex₂ ∈ E.quadratic.support) : entryIndex₂.2.sectorPair ∈ s :=
    hE (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))
  have hl (entryIndex₁ : symmetricLaws.TensoratorEntryIndex sectors) (he : entryIndex₁ ∈ E.linear.support) :
      insertions.readAt q (timesEntry (insertions.op unitorLaws) (constantVec insertions.start
        (E.linear entryIndex₁)) entryIndex₁) =
        E.linear entryIndex₁ *
          ((insertions.overlap ((insertions.pairAt unitorLaws entryIndex₁).forward insertions.identityIndex) q +
            insertions.overlap ((insertions.pairAt unitorLaws entryIndex₁).forward q)
              insertions.identityIndex)/2) := by
    have hv := insertions.reading_entry unitorLaws entryIndex₁ (hlinear entryIndex₁ he)
      (insertions.reading_constant insertions.identityIndex (E.linear entryIndex₁)) q
    have had : insertions.overlap q ((insertions.pairAt unitorLaws entryIndex₁).backward
      insertions.identityIndex) =
        insertions.overlap ((insertions.pairAt unitorLaws entryIndex₁).forward q) insertions.identityIndex :=
      ((insertions.pairAt unitorLaws entryIndex₁).adjoint insertions.resolution q insertions.identityIndex).symm
    rw [had] at hv
    exact hv
  have hq (entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors × symmetricLaws.TensoratorEntryIndex
    sectors) (hr : entryIndex₂ ∈ E.quadratic.support) :
      insertions.readAt q (timesEntry (insertions.op unitorLaws)
        (timesEntry (insertions.op unitorLaws) (constantVec insertions.start (E.quadratic entryIndex₂))
          entryIndex₂.1) entryIndex₂.2) =
        E.quadratic entryIndex₂ *
          ((insertions.overlap ((insertions.pairAt unitorLaws entryIndex₂.2).forward ((insertions.pairAt
            unitorLaws entryIndex₂.1).forward insertions.identityIndex)) q +
            insertions.overlap ((insertions.pairAt unitorLaws entryIndex₂.2).forward ((insertions.pairAt
              unitorLaws entryIndex₂.1).forward q)) insertions.identityIndex)/2) := by
    have hv := insertions.reading_entry unitorLaws entryIndex₂.2 (hquad₂ entryIndex₂ hr)
      (insertions.reading_entry unitorLaws entryIndex₂.1 (hquad₁ entryIndex₂ hr)
        (insertions.reading_constant insertions.identityIndex (E.quadratic entryIndex₂))) q
    have had : insertions.overlap q ((insertions.pairAt unitorLaws entryIndex₂.2).backward
      ((insertions.pairAt unitorLaws entryIndex₂.1).backward insertions.identityIndex)) =
        insertions.overlap ((insertions.pairAt unitorLaws entryIndex₂.2).forward ((insertions.pairAt unitorLaws
          entryIndex₂.1).forward q)) insertions.identityIndex := by
      calc
        _ = insertions.overlap ((insertions.pairAt unitorLaws entryIndex₂.2).forward q)
          ((insertions.pairAt unitorLaws entryIndex₂.1).backward insertions.identityIndex) :=
          ((insertions.pairAt unitorLaws entryIndex₂.2).adjoint insertions.resolution q _).symm
        _ = insertions.overlap ((insertions.pairAt unitorLaws entryIndex₂.1).forward ((insertions.pairAt
          unitorLaws entryIndex₂.2).forward q)) insertions.identityIndex :=
          ((insertions.pairAt unitorLaws entryIndex₂.1).adjoint insertions.resolution _
            insertions.identityIndex).symm
        _ = _ := hc entryIndex₂.1 entryIndex₂.2 (hquad₁ entryIndex₂ hr)
          (hquad₂ entryIndex₂ hr) q insertions.identityIndex
    rw [had] at hv
    exact hv
  have hls :
      insertions.readAt q (∑ entryIndex₁ ∈ E.linear.support,
        timesEntry (insertions.op unitorLaws) (constantVec insertions.start (E.linear entryIndex₁))
          entryIndex₁) =
      ∑ entryIndex₁ ∈ E.linear.support, E.linear entryIndex₁ *
        ((insertions.overlap ((insertions.pairAt unitorLaws entryIndex₁).forward insertions.identityIndex) q +
          insertions.overlap ((insertions.pairAt unitorLaws entryIndex₁).forward q)
            insertions.identityIndex)/2) := by
    rw [map_sum]
    exact Finset.sum_congr rfl hl
  have hqs :
      insertions.readAt q (∑ entryIndex₂ ∈ E.quadratic.support, timesEntry (insertions.op unitorLaws)
        (timesEntry (insertions.op unitorLaws) (constantVec insertions.start (E.quadratic entryIndex₂))
          entryIndex₂.1) entryIndex₂.2) =
      ∑ entryIndex₂ ∈ E.quadratic.support, E.quadratic entryIndex₂ *
        ((insertions.overlap ((insertions.pairAt unitorLaws entryIndex₂.2).forward ((insertions.pairAt
          unitorLaws entryIndex₂.1).forward insertions.identityIndex)) q +
          insertions.overlap ((insertions.pairAt unitorLaws entryIndex₂.2).forward ((insertions.pairAt
            unitorLaws entryIndex₂.1).forward q)) insertions.identityIndex)/2) := by
    rw [map_sum]
    exact Finset.sum_congr rfl hq
  change insertions.readAt q
    ((∑ entryIndex₁ ∈ E.linear.support, timesEntry (insertions.op unitorLaws) (constantVec insertions.start
      (E.linear entryIndex₁)) entryIndex₁) +
      (∑ entryIndex₂ ∈ E.quadratic.support, timesEntry (insertions.op unitorLaws)
        (timesEntry (insertions.op unitorLaws) (constantVec insertions.start (E.quadratic entryIndex₂))
          entryIndex₂.1) entryIndex₂.2) -
      constantVec insertions.start E.target) = 0
  rw [map_sub, map_add, hls, hqs]
  change _ - insertions.readAt q (constantVec (Finsupp.single insertions.identityIndex 1) E.target) = 0
  rw [insertions.readAt_constant, sum_weighted_half, sum_weighted_half]
  have hpq := h insertions.identityIndex q
  have hqp := h q insertions.identityIndex
  unfold kernelCoherence at hpq hqp
  change _ - E.target * ((insertions.overlap insertions.identityIndex q +
    insertions.overlap q insertions.identityIndex)/2) = 0
  linear_combination (1/2 : ℂ) * hpq + (1/2 : ℂ) * hqp

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions
