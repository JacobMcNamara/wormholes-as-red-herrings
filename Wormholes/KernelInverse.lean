module

public import Wormholes.KernelGram

/-!
# Commutation with the inverse kernel matrix

Column and row identities let the same finite double sum be contracted
in either order. Forward commutation therefore implies commutation
with the backward entries.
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

open MorphismDiagrams

attribute [local irreducible] MorphismDiagrams.eval

/-- The row inverse identity expressed through the intrinsic state kernel. -/
def kernelRows (unitorLaws : boundaryOps.UnitorLaws) (b : sectors.Index × sectors.Index)
    (r t : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
      symmetricLaws.coherent.gluing b.1 b.2)
    (p q : insertions.IndexAtBase) : Prop :=
  (∑ c : sectors.InputIndex cylinders b.1 b.2,
    insertions.overlap ((insertions.pairAt unitorLaws ⟨b, r, c⟩).backward
      ((insertions.pairAt unitorLaws ⟨b, t, c⟩).forward p)) q) =
    (if r = t then (1 : ℂ) else 0) * insertions.overlap p q

/-- A forward entry commutes in every kernel pairing with each entry
of an inverse matrix, provided it commutes with the forward matrix. -/
theorem commute_backward (unitorLaws : boundaryOps.UnitorLaws)
    (hcol : ∀ b ∈ s, ∀ c d p q, insertions.kernelGram unitorLaws b c d p q)
    (hrow : ∀ b ∈ s, ∀ r t p q, insertions.kernelRows unitorLaws b r t p q)
    (hc : ∀ entryIndex₁ entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors, entryIndex₁.sectorPair ∈ s →
      entryIndex₂.sectorPair ∈ s → ∀ p q : insertions.IndexAtBase,
      insertions.overlap ((insertions.pairAt unitorLaws entryIndex₁).forward ((insertions.pairAt unitorLaws
        entryIndex₂).forward p)) q =
        insertions.overlap ((insertions.pairAt unitorLaws entryIndex₂).forward ((insertions.pairAt unitorLaws
          entryIndex₁).forward p)) q)
    (entryIndex₁ entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors) (he : entryIndex₁.sectorPair ∈ s)
      (hf : entryIndex₂.sectorPair ∈ s) (p q : insertions.IndexAtBase) :
    insertions.overlap ((insertions.pairAt unitorLaws entryIndex₁).forward ((insertions.pairAt unitorLaws
      entryIndex₂).backward p)) q =
      insertions.overlap ((insertions.pairAt unitorLaws entryIndex₂).backward ((insertions.pairAt unitorLaws
        entryIndex₁).forward p)) q := by
  rcases entryIndex₂ with ⟨b, r, c⟩
  let fw (entryIndex₃ : symmetricLaws.TensoratorEntryIndex sectors) :=
    (insertions.pairAt unitorLaws entryIndex₃).forward
  let bw (entryIndex₃ : symmetricLaws.TensoratorEntryIndex sectors) :=
    (insertions.pairAt unitorLaws entryIndex₃).backward
  have adjf (entryIndex₃ : symmetricLaws.TensoratorEntryIndex sectors) (p q : insertions.IndexAtBase) :
      insertions.overlap (fw entryIndex₃ p) q = insertions.overlap p (bw entryIndex₃ q) :=
    (insertions.pairAt unitorLaws entryIndex₃).adjoint insertions.resolution p q
  have adjb (entryIndex₃ : symmetricLaws.TensoratorEntryIndex sectors) (p q : insertions.IndexAtBase) :
      insertions.overlap (bw entryIndex₃ p) q = insertions.overlap p (fw entryIndex₃ q) :=
    (insertions.pairAt unitorLaws entryIndex₃).act_adjoint insertions.resolution (insertions.resolution
      insertions.empty) true p q
  let total : ℂ :=
    ∑ d : sectors.InputIndex cylinders b.1 b.2,
      ∑ t : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
        symmetricLaws.coherent.gluing b.1 b.2,
        insertions.overlap (bw ⟨b,r,d⟩ (fw entryIndex₁ (fw ⟨b,t,d⟩ (bw ⟨b,t,c⟩ p)))) q
  have hright : total = insertions.overlap (bw ⟨b,r,c⟩ (fw entryIndex₁ p)) q := by
    calc
      total = ∑ d : sectors.InputIndex cylinders b.1 b.2,
          ∑ t : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
            symmetricLaws.coherent.gluing b.1 b.2,
            insertions.overlap (fw ⟨b,t,d⟩ (bw ⟨b,t,c⟩ p)) (bw entryIndex₁ (fw ⟨b,r,d⟩ q)) := by
        dsimp only [total]
        simp_rw [adjb, adjf entryIndex₁]
      _ = ∑ d : sectors.InputIndex cylinders b.1 b.2,
          (if c = d then (1 : ℂ) else 0) * insertions.overlap p (bw entryIndex₁ (fw ⟨b,r,d⟩ q)) := by
        apply Finset.sum_congr rfl
        intro d _
        exact hcol b hf c d p (bw entryIndex₁ (fw ⟨b,r,d⟩ q))
      _ = insertions.overlap p (bw entryIndex₁ (fw ⟨b,r,c⟩ q)) := by
        simp
      _ = insertions.overlap (bw ⟨b,r,c⟩ (fw entryIndex₁ p)) q := by
        rw [adjb, adjf]
  have hleft : total = insertions.overlap (fw entryIndex₁ (bw ⟨b,r,c⟩ p)) q := by
    calc
      total = ∑ d : sectors.InputIndex cylinders b.1 b.2,
          ∑ t : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
            symmetricLaws.coherent.gluing b.1 b.2,
            insertions.overlap (bw ⟨b,r,d⟩ (fw ⟨b,t,d⟩ (fw entryIndex₁ (bw ⟨b,t,c⟩ p)))) q := by
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro t _
        rw [adjb, adjb]
        exact hc entryIndex₁ ⟨b,t,d⟩ he hf (bw ⟨b,t,c⟩ p) (fw ⟨b,r,d⟩ q)
      _ = ∑ t : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
        symmetricLaws.coherent.gluing b.1 b.2,
          ∑ d : sectors.InputIndex cylinders b.1 b.2,
            insertions.overlap (bw ⟨b,r,d⟩ (fw ⟨b,t,d⟩ (fw entryIndex₁ (bw ⟨b,t,c⟩ p)))) q :=
        Finset.sum_comm
      _ = ∑ t : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
        symmetricLaws.coherent.gluing b.1 b.2,
          (if r = t then (1 : ℂ) else 0) * insertions.overlap (fw entryIndex₁ (bw ⟨b,t,c⟩ p)) q := by
        apply Finset.sum_congr rfl
        intro t _
        exact hrow b hf r t (fw entryIndex₁ (bw ⟨b,t,c⟩ p)) q
      _ = insertions.overlap (fw entryIndex₁ (bw ⟨b,r,c⟩ p)) q := by
        simp
  exact hleft.symm.trans hright

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions
