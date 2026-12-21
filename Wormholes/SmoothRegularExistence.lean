module

public import Wormholes.SmoothRegular
public import Wormholes.SmoothChartsBoundary
public import Wormholes.SmoothCutsDegree

/-!
# Regular decompositions with arbitrary prescribed extra cuts
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

/-- Any compact Hausdorff C¹ one-manifold, including the empty and disconnected
cases. Every boundary point is a cut, and arbitrary extra cuts may be retained. -/
theorem exists_regular_decomposition [T2Space M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) 1 M] [CompactSpace M] (D : Finset M) :
    ∃ P : Decomposition M, D ⊆ P.cuts ∧ P.Regular ((𝓡∂ 1).boundary M) := by
  obtain ⟨S,hS⟩ := finite_chartArc_cover_boundary M
  have hs : ∀ x, ∃ a ∈ S, x ∈ interior (Set.range a.path) := by
    intro x
    obtain ⟨a,ha,hx,_⟩ := hS x
    exact ⟨a,ha,hx⟩
  have hf : ((𝓡∂ 1).boundary M).Finite := boundary_finite M
  let E := D ∪ hf.toFinset
  let P := ChartArc.decompose S E hs
  have he : E ⊆ P.cuts := Finset.subset_union_left
  refine ⟨P,Finset.Subset.trans Finset.subset_union_left he,?_,?_⟩
  · intro v hv
    exact he (Finset.mem_union_right _ (hf.mem_toFinset.mpr hv))
  intro v hv
  obtain ⟨a,ha,hi,hm⟩ := hS v
  obtain ⟨hl,hu⟩ := ChartArc.ends_mem E ha
  rw [P.adjacent_eq hv a hl hu hi,a.subdivision_degree P.cuts hl hu hv (interior_subset hi)]
  change (if v ∈ a.middle then 2 else 1) = if (𝓡∂ 1).IsBoundaryPoint v then 1 else 2
  by_cases h : (𝓡∂ 1).IsBoundaryPoint v <;> simp [hm,h]

end Wormholes.SmoothOne
