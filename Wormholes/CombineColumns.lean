module

public import Wormholes.SectorDecompositionColumn
public import Wormholes.TensorFrames

/-!
# Columns for a direct sum of direct sums

A column for the whole sum is determined by its projections onto the summands. The same decomposition respects finite linear combinations of columns.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.SectorRepresentatives.SectorDecomposition

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
  {X : ProjectorImage bordisms partitionFunction traceFolds}

/-- A column depends linearly on its finite family of scalar coordinates. -/
theorem column_sum_smul (T : sectors.SectorDecomposition X) (m : sectors.Index)
    {I : Type*} [Fintype I] (a : I → ℂ)
    (v : I → ∀ p : T.Index, m = T.sectorIndex p → ℂ) :
    T.column m (fun p h => ∑ r, a r * v r p h) =
      ∑ r, a r • T.column m (v r) := by
  unfold column
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : m = T.sectorIndex p
  · simp only [dite_eq_left h, Finset.sum_smul, smul_smul]
  · simp only [dite_eq_right h, smul_zero, Finset.sum_const_zero]

variable {I : Type*} [Fintype I]
  (Y : I → ProjectorImage bordisms partitionFunction traceFolds)
  (inc : ∀ p, Y p ⟶ X) (ret : ∀ p, X ⟶ Y p) (V : ∀ p, sectors.SectorDecomposition (Y p))
  (hd : ∀ p, ret p = imageDagger partitionFunction traceFolds (inc p))
  (hi : ∀ p, inc p ≫ ret p = 𝟙 (Y p))
  (ho : ∀ p q, p ≠ q → inc p ≫ ret q = 0)
  (ht : ∑ p, ret p ≫ inc p = 𝟙 X)

/-- A column for the direct sum is the sum of the constituent columns
followed by their outer inclusions. -/
theorem column_combine (m : sectors.Index)
    (v : ∀ pq : Σ p, (V p).Index, m = (V pq.1).sectorIndex pq.2 → ℂ) :
    (combine Y inc ret V hd hi ho ht).column m v =
      ∑ p, (V p).column m (fun q h => v ⟨p, q⟩ h) ≫ inc p := by
  change (∑ pq : Σ p, (V p).Index, if h : m = (V pq.1).sectorIndex pq.2 then
    v pq h • (eqToHom (congrArg sectors.rep h) ≫ ((V pq.1).incl pq.2 ≫ inc pq.1))
    else 0) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [column, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : m = (V p).sectorIndex q
  · simp only [dite_eq_left h, Linear.smul_comp, Category.assoc]
  · simp only [dite_eq_right h, Limits.zero_comp]

/-- Taking direct sums commutes with separate finite linear combinations
of the columns in each summand. -/
theorem column_combine_weighted (m : sectors.Index)
    (D : I → Type*) [∀ p, Fintype (D p)] (a : ∀ p, D p → ℂ)
    (w : ∀ p, D p → ∀ q : (V p).Index, m = (V p).sectorIndex q → ℂ) :
    (combine Y inc ret V hd hi ho ht).column m
        (fun pq h => ∑ r, a pq.1 r * w pq.1 r pq.2 h) =
      ∑ p, ∑ r, a p r • ((V p).column m (w p r) ≫ inc p) := by
  calc
    _ = ∑ p, (V p).column m (fun q h => ∑ r, a p r * w p r q h) ≫ inc p :=
      column_combine Y inc ret V hd hi ho ht m
        (fun (pq : Σ p, (V p).Index) h => ∑ r, a pq.1 r * w pq.1 r pq.2 h)
    _ = _ := ?_
  apply Finset.sum_congr rfl
  intro p _
  rw [column_sum_smul, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro r _
  rw [Linear.smul_comp]

end Wormholes.TracePairingData.SectorRepresentatives.SectorDecomposition
