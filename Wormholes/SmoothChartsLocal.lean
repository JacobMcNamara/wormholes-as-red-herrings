module

public import Wormholes.SmoothCharts
public import Wormholes.SmoothChartsCompact

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Manifold Topology

/-- The one-dimensional Euclidean half-space is the nonnegative real line. -/
def halfLineHomeomorph : EuclideanHalfSpace 1 ≃ₜ NNReal where
  toFun x := ⟨x.val 0, x.property⟩
  invFun x := ⟨WithLp.toLp 2 (fun _ => x.val), x.property⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

section Local

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- The inclusion of a real closed interval with nonnegative endpoints into
the half-line. -/
def nonnegInterval (l h : NNReal) : C(Set.Icc (l : ℝ) (h : ℝ), NNReal) where
  toFun z := ⟨z.val, l.property.trans z.property.1⟩
  continuous_toFun := by fun_prop

theorem nonnegInterval_mem (l h : NNReal) (z : Set.Icc (l : ℝ) (h : ℝ)) :
    nonnegInterval l h z ∈ Set.Icc l h := z.property

theorem nonnegInterval_range (l h : NNReal) :
    Set.range (nonnegInterval l h) = Set.Icc l h := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact nonnegInterval_mem l h x
  · intro hz
    exact ⟨⟨z.val, hz⟩, rfl⟩

theorem nonnegInterval_middle (l h : NNReal) :
    nonnegInterval l h '' {z | (l : ℝ) < z.val ∧ z.val < (h : ℝ)} = Set.Ioo l h := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    exact ⟨⟨z.val, ⟨hz.1.le, hz.2.le⟩⟩, hz, rfl⟩

/-- A closed subinterval of a half-line chart defines an embedded arc. -/
def chartArc (e : OpenPartialHomeomorph M NNReal) (l h : NNReal) (hlt : l < h)
    (hsub : Set.Icc l h ⊆ e.target) : ChartArc M where
  lo := l
  hi := h
  lt := hlt
  path := ⟨fun z => e.symm (nonnegInterval l h z),
    e.continuousOn_symm.comp_continuous (nonnegInterval l h).continuous
      (fun z => hsub (nonnegInterval_mem l h z))⟩
  embedding := by
    refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact e.continuousOn_symm.comp_continuous (nonnegInterval l h).continuous
        (fun z => hsub (nonnegInterval_mem l h z))
    · intro z w heq
      have heq' := e.symm.injOn (hsub (nonnegInterval_mem l h z))
        (hsub (nonnegInterval_mem l h w)) heq
      have hv : ((nonnegInterval l h z : NNReal) : ℝ) =
          ((nonnegInterval l h w : NNReal) : ℝ) := congrArg NNReal.toReal heq'
      exact Subtype.ext hv
  open_middle := by
    change IsOpen ((fun z => e.symm (nonnegInterval l h z)) '' _)
    rw [← Set.image_image, nonnegInterval_middle]
    exact e.isOpen_image_symm_of_subset_target isOpen_Ioo (Ioo_subset_Icc_self.trans hsub)

theorem chartArc_range (e : OpenPartialHomeomorph M NNReal) (l h : NNReal) (hlt : l < h)
    (hsub : Set.Icc l h ⊆ e.target) :
    Set.range (chartArc e l h hlt hsub).path = e.symm '' Set.Icc l h := by
  change Set.range (e.symm ∘ nonnegInterval l h) = _
  rw [Set.range_comp, nonnegInterval_range]

/-- A chart interval that is a neighborhood gives an ambient interior point. -/
theorem chartArc_mem_interior (e : OpenPartialHomeomorph M NNReal) {x : M}
    (hx : x ∈ e.source) (l h : NNReal) (hlt : l < h)
    (hsub : Set.Icc l h ⊆ e.target) (hnhds : Set.Icc l h ∈ 𝓝 (e x)) :
    x ∈ interior (Set.range (chartArc e l h hlt hsub).path) := by
  rw [chartArc_range, mem_interior_iff_mem_nhds]
  simpa only [e.left_inv hx] using e.symm.image_mem_nhds (e.map_source hx) hnhds

/-- Each point of a Hausdorff half-line charted space lies in the interior
of the image of a compact embedded interval. This includes boundary points. -/
theorem exists_chartArc_interior [ChartedSpace (EuclideanHalfSpace 1) M] (x : M) :
    ∃ a : ChartArc M, x ∈ interior (Set.range a.path) := by
  let e : OpenPartialHomeomorph M NNReal :=
    (chartAt (EuclideanHalfSpace 1) x).trans halfLineHomeomorph.toOpenPartialHomeomorph
  have hx : x ∈ e.source := by
    simp [e, mem_chart_source]
  obtain ⟨l, h, hy, hnhds, hsub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (e.open_target.mem_nhds (e.map_source hx))
  have hlt : l < h := by
    have hboth : Set.Icc l h ∩ Set.Ioi (e x) ∈ 𝓝[>] e x :=
      Filter.inter_mem (nhdsWithin_le_nhds hnhds) self_mem_nhdsWithin
    obtain ⟨z, hz, hzx⟩ := Filter.nonempty_of_mem hboth
    exact hy.1.trans_lt (hzx.trans_le hz.2)
  exact ⟨chartArc e l h hlt hsub, chartArc_mem_interior e hx l h hlt hsub hnhds⟩

/-- A compact Hausdorff half-line charted space has a finite cover by the
interiors of compact embedded interval images. No differentiability is needed. -/
theorem finite_chartArc_cover (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 1) M] [CompactSpace M] :
    ∃ S : Finset (ChartArc M), ∀ x, ∃ a ∈ S, x ∈ interior (Set.range a.path) :=
  finite_open_cover (fun a : ChartArc M => interior (Set.range a.path))
    (fun _ => isOpen_interior) exists_chartArc_interior

end Local

end Wormholes.SmoothOne
