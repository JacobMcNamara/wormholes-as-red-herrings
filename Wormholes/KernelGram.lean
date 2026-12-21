module

public import Wormholes.TensoratorEntryPairing

/-!
# Kernel Gram identities imply null Gram test vectors

Read each quadratic Gram term against a sample state. Adjointness and
kernel commutation express both halves through the same column Gram
sum, so the intrinsic Gram identity cancels the constant term.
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

open MorphismDiagrams ComplexCoordinates

attribute [local irreducible] MorphismDiagrams.eval

/-- The column Gram sum expressed directly through the intrinsic state kernel. -/
def kernelGram (unitorLaws : boundaryOps.UnitorLaws) (b : sectors.Index × sectors.Index)
    (c d : sectors.InputIndex cylinders b.1 b.2) (p q : insertions.IndexAtBase) : Prop :=
  (∑ r : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing b.1 b.2,
    insertions.overlap ((insertions.pairAt unitorLaws ⟨b, r, d⟩).forward ((insertions.pairAt unitorLaws ⟨b,
      r, c⟩).backward p)) q) =
      (if c = d then (1 : ℂ) else 0) * insertions.overlap p q

/-- Kernel Gram identities and forward/backward commutation annihilate the Gram test vector. -/
theorem squared_gram (unitorLaws : boundaryOps.UnitorLaws) (b : sectors.Index × sectors.Index) (hb : b ∈ s)
    (c d : sectors.InputIndex cylinders b.1 b.2)
    (hc : ∀ e f : symmetricLaws.TensoratorEntryIndex sectors, e.sectorPair ∈ s → f.sectorPair ∈ s → ∀ p q :
      insertions.IndexAtBase,
      insertions.overlap ((insertions.pairAt unitorLaws e).forward ((insertions.pairAt unitorLaws f).backward
        p)) q =
        insertions.overlap ((insertions.pairAt unitorLaws f).backward ((insertions.pairAt unitorLaws e).forward
          p)) q)
    (h : ∀ p q : insertions.IndexAtBase, insertions.kernelGram unitorLaws b c d p q) :
    insertions.squared (symmetricLaws.gramVec sectors (insertions.op unitorLaws) insertions.start b c d) =
      0 := by
  have hs (r : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing b.1 b.2)
      (p q : insertions.IndexAtBase) :
      insertions.overlap q ((insertions.pairAt unitorLaws ⟨b, r, d⟩).backward ((insertions.pairAt unitorLaws
        ⟨b, r, c⟩).forward p)) =
        insertions.overlap ((insertions.pairAt unitorLaws ⟨b, r, d⟩).forward
          ((insertions.pairAt unitorLaws ⟨b, r, c⟩).backward q)) p := by
    calc
      _ = insertions.overlap ((insertions.pairAt unitorLaws ⟨b, r, d⟩).forward q)
          ((insertions.pairAt unitorLaws ⟨b, r, c⟩).forward p) :=
        ((insertions.pairAt unitorLaws ⟨b, r, d⟩).adjoint insertions.resolution q
          ((insertions.pairAt unitorLaws ⟨b, r, c⟩).forward p)).symm
      _ = insertions.overlap ((insertions.pairAt unitorLaws ⟨b, r, c⟩).backward
          ((insertions.pairAt unitorLaws ⟨b, r, d⟩).forward q)) p :=
        ((insertions.pairAt unitorLaws ⟨b, r, c⟩).act_adjoint insertions.resolution (insertions.resolution
          insertions.empty) true
          ((insertions.pairAt unitorLaws ⟨b, r, d⟩).forward q) p).symm
      _ = _ := (hc ⟨b, r, d⟩ ⟨b, r, c⟩ hb hb q p).symm
  apply (insertions.squared_eq_zero_iff _).mpr
  intro q
  have ht (r : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing b.1 b.2) :
      insertions.readAt q (timesEntry (insertions.op unitorLaws) (adjointVec (insertions.op unitorLaws)
        insertions.start ⟨b, r, c⟩) ⟨b, r, d⟩) =
        (insertions.overlap ((insertions.pairAt unitorLaws ⟨b, r, d⟩).forward
            ((insertions.pairAt unitorLaws ⟨b, r, c⟩).backward insertions.identityIndex)) q +
          insertions.overlap ((insertions.pairAt unitorLaws ⟨b, r, d⟩).forward
            ((insertions.pairAt unitorLaws ⟨b, r, c⟩).backward q)) insertions.identityIndex) / 2 := by
    have hr := (insertions.reading_entry unitorLaws ⟨b, r, d⟩ hb
      (insertions.reading_adjoint unitorLaws ⟨b, r, c⟩ hb insertions.identityIndex)) q
    rw [hs] at hr
    simpa only [start, one_mul] using hr
  have hk := h insertions.identityIndex q
  have hq := h q insertions.identityIndex
  dsimp only [kernelGram] at hk hq
  have hconst : insertions.readAt q (constantVec insertions.start (if c = d then (1 : ℂ) else 0)) =
      (if c = d then (1 : ℂ) else 0) * ((insertions.overlap insertions.identityIndex q +
        insertions.overlap q insertions.identityIndex) / 2) :=
    insertions.readAt_constant insertions.identityIndex q (if c = d then 1 else 0)
  simp only [gramVec, map_sub, map_sum]
  simp_rw [ht]
  rw [hconst, ← Finset.sum_div, Finset.sum_add_distrib, hk, hq]
  ring

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions
