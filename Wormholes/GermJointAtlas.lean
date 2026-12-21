module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Smooth structure on the union of two open images

Transport the two atlases to the joint space. On an overlap the new
coordinate change is the old inverse chart, the given overlap map, and
the new chart, in that order. Within one image the overlap map is the
identity wherever it is defined.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.JointAtlas

open Set Filter IsManifold
open scoped Manifold Topology ContDiff

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (ModelSpace : Type*) [TopologicalSpace ModelSpace] [ChartedSpace ModelSpace X] [ChartedSpace ModelSpace Y]

/-- Use every transported chart and prefer a left chart at a point
which belongs to both images. -/
@[instance_reducible] def charts (l : OpenPartialHomeomorph X Z) (r : OpenPartialHomeomorph Y Z)
    (cover : ∀ z, z ∈ l.target ∨ z ∈ r.target) : ChartedSpace ModelSpace Z := by
  classical
  exact {
    atlas := {e | (∃ c ∈ atlas ModelSpace X, e = l.symm.trans c) ∨
      (∃ d ∈ atlas ModelSpace Y, e = r.symm.trans d)}
    chartAt := fun z => if z ∈ l.target then l.symm.trans (chartAt ModelSpace (l.symm z))
      else r.symm.trans (chartAt ModelSpace (r.symm z))
    mem_chart_source := by
      intro z
      split
      · exact ⟨by assumption, mem_chart_source ModelSpace _⟩
      · exact ⟨(cover z).resolve_left (by assumption), mem_chart_source ModelSpace _⟩
    chart_mem_atlas := by
      intro z
      split
      · exact Or.inl ⟨_, chart_mem_atlas ModelSpace (l.symm z), rfl⟩
      · exact Or.inr ⟨_, chart_mem_atlas ModelSpace (r.symm z), rfl⟩
  }

variable {ModelSpace} {VectorSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) [IsManifold smoothModel ∞ X]
    [IsManifold smoothModel ∞ Y]

private theorem transition (l : OpenPartialHomeomorph X Z) (r : OpenPartialHomeomorph Y Z)
    (h : ContMDiffOn smoothModel smoothModel ∞ (r.symm ∘ l) (l.source ∩ l ⁻¹' r.target))
    {c : OpenPartialHomeomorph X ModelSpace} {d : OpenPartialHomeomorph Y ModelSpace}
    (hc : c ∈ atlas ModelSpace X) (hd : d ∈ atlas ModelSpace Y) :
    ContMDiffOn smoothModel smoothModel ∞ ((l.symm.trans c).symm.trans (r.symm.trans d))
      ((l.symm.trans c).symm.trans (r.symm.trans d)).source := by
  have hc' := contMDiffOn_symm_of_mem_maximalAtlas (I := smoothModel) (n := ∞) (subset_maximalAtlas hc)
  have hd' := contMDiffOn_of_mem_maximalAtlas (I := smoothModel) (n := ∞) (subset_maximalAtlas hd)
  change ContMDiffOn smoothModel smoothModel ∞ (d ∘ (r.symm ∘ l) ∘ c.symm)
    ((l.symm.trans c).symm.trans (r.symm.trans d)).source
  refine hd'.comp (h.comp (hc'.mono ?_) ?_) ?_
  · exact fun _ hx => hx.1.1
  · exact fun _ hx => ⟨hx.1.2, hx.2.1⟩
  · exact fun _ hx => hx.2.2

omit [IsManifold smoothModel ∞ X] in
private theorem self_overlap (l : OpenPartialHomeomorph X Z) :
    ContMDiffOn smoothModel smoothModel ∞ (l.symm ∘ l) (l.source ∩ l ⁻¹' l.target) :=
  contMDiffOn_id.congr fun _ hx => l.left_inv hx.1

/-- An open partial homeomorphism is smooth in both directions
when every preferred chart occurs among the transported charts. -/
theorem smooth_of_charts [ChartedSpace ModelSpace Z] [IsManifold smoothModel ∞ Z]
    (l : OpenPartialHomeomorph X Z)
    (hc : ∀ x, l.symm.trans (chartAt ModelSpace x) ∈ atlas ModelSpace Z) :
    ContMDiffOn smoothModel smoothModel ∞ l l.source ∧ ContMDiffOn smoothModel smoothModel ∞ l.symm
      l.target := by
  constructor
  · intro x hx
    let c := chartAt ModelSpace x
    let a := l.symm.trans c
    have h₁ : c ∈ maximalAtlas smoothModel ∞ X := chart_mem_maximalAtlas x
    have h₂ : a ∈ maximalAtlas smoothModel ∞ Z := subset_maximalAtlas (hc x)
    have hc₁ : x ∈ c.source := mem_chart_source ModelSpace x
    have ha : c x ∈ a.target :=
      ⟨c.map_source hc₁, show c.symm (c x) ∈ l.source by rwa [c.left_inv hc₁]⟩
    have h := (contMDiffAt_symm_of_mem_maximalAtlas h₂ ha).comp x
      (contMDiffAt_of_mem_maximalAtlas h₁ hc₁)
    refine ContMDiffAt.contMDiffWithinAt (h.congr_of_eventuallyEq ?_)
    filter_upwards [c.eventually_left_inverse hc₁] with y hy
    exact congrArg l hy.symm
  · intro z hz
    let x := l.symm z
    let c := chartAt ModelSpace x
    let a := l.symm.trans c
    have h₁ : c ∈ maximalAtlas smoothModel ∞ X := chart_mem_maximalAtlas x
    have h₂ : a ∈ maximalAtlas smoothModel ∞ Z := subset_maximalAtlas (hc x)
    have hc₁ : x ∈ c.source := mem_chart_source ModelSpace x
    have ha : z ∈ a.source := ⟨hz, hc₁⟩
    have hc₂ : a z ∈ c.target := c.map_source hc₁
    have h := (contMDiffAt_symm_of_mem_maximalAtlas h₁ hc₂).comp z
      (contMDiffAt_of_mem_maximalAtlas h₂ ha)
    refine ContMDiffAt.contMDiffWithinAt (h.congr_of_eventuallyEq ?_)
    filter_upwards [a.open_source.mem_nhds ha] with w hw
    exact (c.left_inv (show l.symm w ∈ c.source from hw.2)).symm

variable (l : OpenPartialHomeomorph X Z) (r : OpenPartialHomeomorph Y Z)
  (cover : ∀ z, z ∈ l.target ∨ z ∈ r.target)
  (h : ContMDiffOn smoothModel smoothModel ∞ (r.symm ∘ l) (l.source ∩ l ⁻¹' r.target))
  (k : ContMDiffOn smoothModel smoothModel ∞ (l.symm ∘ r) (r.source ∩ r ⁻¹' l.target))

include h k

/-- The two overlap conditions suffice for a smooth atlas. -/
theorem manifold :
    letI := charts ModelSpace l r cover
    IsManifold smoothModel ∞ Z := by
  let _ := charts ModelSpace l r cover
  have hs : ∀ {a b : OpenPartialHomeomorph Z ModelSpace}, a ∈ atlas ModelSpace Z → b ∈ atlas ModelSpace Z →
      ContMDiffOn smoothModel smoothModel ∞ (a.symm.trans b) (a.symm.trans b).source := by
    rintro a b (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
    · exact transition smoothModel l l (self_overlap smoothModel l) hc hd
    · exact transition smoothModel l r h hc hd
    · exact transition smoothModel r l k hc hd
    · exact transition smoothModel r r (self_overlap smoothModel r) hc hd
  refine { compatible := ?_ }
  intro a b ha hb
  have hm := (a.symm.trans b).mem_maximalAtlas_of_contMDiffOn (hs ha hb) (hs hb ha)
  simpa [OpenPartialHomeomorph.refl_trans, OpenPartialHomeomorph.refl_symm] using
    compatible_of_mem_maximalAtlas (subset_maximalAtlas (chartedSpaceSelf_atlas.mpr rfl)) hm

/-- Both given identifications are smooth in both directions. -/
theorem smooth :
    letI := charts ModelSpace l r cover
    ContMDiffOn smoothModel smoothModel ∞ l l.source ∧ ContMDiffOn smoothModel smoothModel ∞ l.symm l.target ∧
      ContMDiffOn smoothModel smoothModel ∞ r r.source ∧ ContMDiffOn smoothModel smoothModel ∞ r.symm
        r.target := by
  let _ := charts ModelSpace l r cover
  have _ : IsManifold smoothModel ∞ Z := manifold smoothModel l r cover h k
  have hl := smooth_of_charts smoothModel l fun x => Or.inl ⟨_, chart_mem_atlas ModelSpace x, rfl⟩
  have hr := smooth_of_charts smoothModel r fun y => Or.inr ⟨_, chart_mem_atlas ModelSpace y, rfl⟩
  exact ⟨hl.1, hl.2, hr⟩

include cover in
theorem exists_manifold :
    ∃ c : ChartedSpace ModelSpace Z, letI := c
      IsManifold smoothModel ∞ Z ∧ ContMDiffOn smoothModel smoothModel ∞ l l.source ∧
        ContMDiffOn smoothModel smoothModel ∞ l.symm l.target ∧
        ContMDiffOn smoothModel smoothModel ∞ r r.source ∧ ContMDiffOn smoothModel smoothModel ∞ r.symm
          r.target :=
  ⟨charts ModelSpace l r cover, manifold smoothModel l r cover h k, smooth smoothModel l r cover h k⟩

end Wormholes.Spatial.Germ.JointAtlas
