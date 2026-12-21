module

public import Wormholes.BUCategoricalDimension

/-!
# The positive trace at an approximate identity

In finite dimension the trace involves a finite resolution. In infinite
dimension any prescribed lower bound is already detected by finitely
many terms. This works for nets and needs no separability assumption.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {A B V : Obj}
    (cylinders : bordisms.CylinderSemigroup)

local notation "I[" A "]" => identityProjector partitionFunction traceFolds A
local notation "E[" A "]" => ofProjector (identityProjector partitionFunction traceFolds A)

set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 80000

open Filter
open scoped Topology

variable {α : Type*} {l : Filter α}

private theorem tendsto_tsum {ι : Type*} (u : α → ι → ℝ≥0∞) (v : ι → ℝ≥0∞)
    (hu : ∀ i, Tendsto (fun t => u t i) l (𝓝 (v i)))
    (hf : (∑' i, v i) ≠ ∞ → Finite ι) :
    Tendsto (fun t => ∑' i, u t i) l (𝓝 (∑' i, v i)) := by
  have hfin (s : Finset ι) :
      Tendsto (fun t => ∑ i ∈ s, u t i) l (𝓝 (∑ i ∈ s, v i)) :=
    tendsto_finsetSum s fun i _ => hu i
  by_cases h : (∑' i, v i) = ∞
  · rw [h, ENNReal.tendsto_nhds_top_iff_nat]
    intro n
    have hn : (n : ℝ≥0∞) < ∑' i, v i := by rw [h]; exact ENNReal.natCast_lt_top n
    rw [tsum_eq_iSup_sum] at hn
    obtain ⟨s,hs⟩ := lt_iSup_iff.mp hn
    filter_upwards [(hfin s).eventually (lt_mem_nhds hs)] with t ht
    exact lt_of_lt_of_le ht (sum_le_tsum s)
  · let _ := @Fintype.ofFinite ι (hf h)
    simp only [tsum_fintype]
    exact hfin Finset.univ

variable {X : CBU.{w} bordisms partitionFunction traceFolds}

/-- For a positive family converging ultraweakly to the identity, the
trace tends to the categorical dimension, possibly infinity. -/
theorem positiveTrace_tendsto_dimension {f : α → (X ⟶ X)}
    (h : Tendsto (fun t => weak (f t)) l (𝓝 (weak (𝟙 X)))) :
    Tendsto (fun t => positiveTrace cylinders (f t)) l (𝓝 (dimension cylinders X)) := by
  let d := Classical.choice (atomic cylinders X)
  let a (i : d.occurrences) (g : X ⟶ X) :=
    d.sectorDimension cylinders i * ENNReal.ofReal (sectorCoeff (d.sector cylinders i) i.val.inclusion i.val.inclusion g).re
  refine tendsto_tsum (fun t i => a i (f t)) (fun i => a i (𝟙 X)) ?_
    ((finiteDimensional_iff cylinders d).mp)
  intro i
  have hc := (sectorCoeff_continuous (d.sector cylinders i) i.val.inclusion i.val.inclusion).continuousAt.tendsto.comp h
  simp only [Function.comp_def, fromWeak_weak] at hc
  exact ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp
    ((Complex.continuous_re.tendsto _).comp hc)) (Or.inr (d.sectorDimension_ne_top cylinders i))

end Wormholes.TracePairingData.CBU
