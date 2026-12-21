module

public import Wormholes.SmoothChartsLocal
public import Wormholes.SmoothBoundary
public import Wormholes.SmoothArcEnds
public import Wormholes.SmoothChartsBoundaryNNReal

/-!
# Interval chart covers detecting the manifold boundary
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold Topology

variable {M : Type*} [TopologicalSpace M]

/-- A half-space chart expressed in the nonnegative real coordinate. -/
def halfLineChart (c : OpenPartialHomeomorph M (EuclideanHalfSpace 1)) :
    OpenPartialHomeomorph M NNReal :=
  c.trans halfLineHomeomorph.toOpenPartialHomeomorph

@[simp] theorem halfLineChart_source (c : OpenPartialHomeomorph M (EuclideanHalfSpace 1)) :
    (halfLineChart c).source = c.source := by simp [halfLineChart]

@[simp] theorem halfLineChart_apply (c : OpenPartialHomeomorph M (EuclideanHalfSpace 1))
    (x : M) : halfLineChart c x = halfLineHomeomorph (c x) := rfl

section Boundary

variable [ChartedSpace (EuclideanHalfSpace 1) M] [IsManifold (𝓡∂ 1) 1 M]

/-- An atlas chart sends precisely the boundary points of its source to zero. -/
theorem boundary_chart_eq_zero_iff (c : OpenPartialHomeomorph M (EuclideanHalfSpace 1))
    (hc : c ∈ atlas (EuclideanHalfSpace 1) M) {x : M} (hx : x ∈ c.source) :
    c x = 0 ↔ (𝓡∂ 1).IsBoundaryPoint x := by
  constructor
  · intro hz
    by_contra hb
    have hi := ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint x).mpr hb
    have hi' := ((𝓡∂ 1).isInteriorPoint_iff_of_mem_atlas (n := 1) (by simp) hc hx).mp hi
    have hpos := c.interior_extend_target_subset_interior_range hi'
    change (𝓡∂ 1) (c x) ∈ interior (Set.range (𝓡∂ 1)) at hpos
    simp only [hz, modelWithCornersEuclideanHalfSpace_zero,
      interior_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq] at hpos
    change (0 : ℝ) < 0 at hpos
    exact lt_irrefl _ hpos
  · exact boundary_chart_eq_zero c hc hx

theorem halfLineChart_eq_zero_iff (c : OpenPartialHomeomorph M (EuclideanHalfSpace 1))
    (hc : c ∈ atlas (EuclideanHalfSpace 1) M) {x : M} (hx : x ∈ c.source) :
    halfLineChart c x = 0 ↔ (𝓡∂ 1).IsBoundaryPoint x := by
  rw [halfLineChart_apply, ← boundary_chart_eq_zero_iff c hc hx]
  change halfLineHomeomorph (c x) = halfLineHomeomorph 0 ↔ c x = 0
  exact halfLineHomeomorph.injective.eq_iff

end Boundary

section Arc

variable [T2Space M]

theorem chartArc_middle (e : OpenPartialHomeomorph M NNReal) (l h : NNReal) (hlt : l < h)
    (hsub : Set.Icc l h ⊆ e.target) :
    (chartArc e l h hlt hsub).middle = e.symm '' Set.Ioo l h := by
  change (fun z : Set.Icc (l : ℝ) (h : ℝ) => e.symm (nonnegInterval l h z)) ''
    {z | (l : ℝ) < z.val ∧ z.val < (h : ℝ)} = _
  conv_lhs => rw [← Set.image_image]
  rw [nonnegInterval_middle]

theorem chartArc_interior_coord (e : OpenPartialHomeomorph M NNReal) (l h : NNReal)
    (hlt : l < h) (hsub : Set.Icc l h ⊆ e.target) {x : M}
    (hx : x ∈ interior (Set.range (chartArc e l h hlt hsub).path)) :
    x ∈ e.source ∧ e x ∈ interior (Set.Icc l h) := by
  have hr := interior_subset hx
  rw [chartArc_range] at hr
  have hs : x ∈ e.source := by
    obtain ⟨y, hy, rfl⟩ := hr
    exact e.map_target (hsub hy)
  refine ⟨hs, mem_interior_iff_mem_nhds.mpr ?_⟩
  have hn := e.image_mem_nhds hs (mem_interior_iff_mem_nhds.mp hx)
  rw [chartArc_range] at hn
  have heq : e '' e.symm '' Set.Icc l h = Set.Icc l h :=
    e.image_symm_image_of_subset_target hsub
  rwa [heq] at hn

/-- In the ambient interior of a chart arc, its open middle is precisely
the set of points that are not on the manifold boundary. -/
theorem chartArc_middle_iff_not_boundary [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) 1 M]
    (c : OpenPartialHomeomorph M (EuclideanHalfSpace 1))
    (hc : c ∈ atlas (EuclideanHalfSpace 1) M) (l h : NNReal) (hlt : l < h)
    (hsub : Set.Icc l h ⊆ (halfLineChart c).target) {x : M}
    (hx : x ∈ interior (Set.range (chartArc (halfLineChart c) l h hlt hsub).path)) :
    x ∈ (chartArc (halfLineChart c) l h hlt hsub).middle ↔
      ¬ (𝓡∂ 1).IsBoundaryPoint x := by
  let e := halfLineChart c
  obtain ⟨hs, hcoord⟩ := chartArc_interior_coord e l h hlt hsub hx
  have hm : x ∈ (chartArc e l h hlt hsub).middle ↔ e x ∈ Set.Ioo l h := by
    rw [chartArc_middle]
    constructor
    · rintro ⟨y, hyopen, rfl⟩
      simpa only [e.right_inv (hsub (Ioo_subset_Icc_self hyopen))] using hyopen
    · intro hy
      exact ⟨e x, hy, e.left_inv hs⟩
  exact hm.trans ((nnreal_Icc_interior hcoord).trans
    (not_congr (halfLineChart_eq_zero_iff c hc (by simpa [e] using hs))))

end Arc

section Cover

variable [T2Space M] [ChartedSpace (EuclideanHalfSpace 1) M] [IsManifold (𝓡∂ 1) 1 M]

/-- Each point has a compact chart arc detecting the manifold boundary
throughout the ambient interior of its image. -/
theorem exists_chartArc_interior_boundary (x : M) :
    ∃ a : ChartArc M, x ∈ interior (Set.range a.path) ∧
      ∀ y ∈ interior (Set.range a.path), y ∈ a.middle ↔ ¬ (𝓡∂ 1).IsBoundaryPoint y := by
  let c := chartAt (EuclideanHalfSpace 1) x
  let e := halfLineChart c
  have hx : x ∈ e.source := by simp [e, c, mem_chart_source]
  obtain ⟨l, h, hy, hnhds, hsub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (e.open_target.mem_nhds (e.map_source hx))
  have hlt : l < h := by
    have hboth : Set.Icc l h ∩ Set.Ioi (e x) ∈ 𝓝[>] e x :=
      Filter.inter_mem (nhdsWithin_le_nhds hnhds) self_mem_nhdsWithin
    obtain ⟨z, hz, hzx⟩ := Filter.nonempty_of_mem hboth
    exact hy.1.trans_lt (hzx.trans_le hz.2)
  refine ⟨chartArc e l h hlt hsub, chartArc_mem_interior e hx l h hlt hsub hnhds, ?_⟩
  intro y hy
  exact chartArc_middle_iff_not_boundary c (chart_mem_atlas _ _) l h hlt hsub hy

/-- A compact C¹ Hausdorff one-manifold admits a finite interval cover whose
open middles distinguish its interior points from its boundary points. -/
theorem finite_chartArc_cover_boundary (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 1) M] [IsManifold (𝓡∂ 1) 1 M] [CompactSpace M] :
    ∃ S : Finset (ChartArc M), ∀ x, ∃ a ∈ S, x ∈ interior (Set.range a.path) ∧
      (x ∈ a.middle ↔ ¬ (𝓡∂ 1).IsBoundaryPoint x) := by
  let GoodArc := {a : ChartArc M // ∀ y ∈ interior (Set.range a.path),
    y ∈ a.middle ↔ ¬ (𝓡∂ 1).IsBoundaryPoint y}
  have hcover : ∀ x : M, ∃ a : GoodArc, x ∈ interior (Set.range a.val.path) := by
    intro x
    obtain ⟨a, hx, ha⟩ := exists_chartArc_interior_boundary x
    exact ⟨⟨a, ha⟩, hx⟩
  obtain ⟨S, hS⟩ := finite_open_cover (fun a : GoodArc => interior (Set.range a.val.path))
    (fun _ => isOpen_interior) hcover
  refine ⟨S.image Subtype.val, ?_⟩
  intro x
  obtain ⟨a, ha, hx⟩ := hS x
  exact ⟨a.val, Finset.mem_image.mpr ⟨a, ha, rfl⟩, hx, a.property x hx⟩

end Cover

end Wormholes.SmoothOne
