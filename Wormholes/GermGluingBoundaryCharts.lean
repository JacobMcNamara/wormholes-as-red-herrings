module

public import Wormholes.GermGluingFrontier
public import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Smooth boundary charts after gluing

A boundary chart identifies the germ of a region with that of
a fixed subset of the model space. At a point of the remaining
boundary, use the inverse of the corresponding open embedding
to obtain such a chart on the glued manifold.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ

open Filter Set
open scoped Topology Manifold ContDiff

variable {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace]
  (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) (D : Set ModelSpace)
  {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace ModelSpace X] [ChartedSpace ModelSpace Y] [ChartedSpace ModelSpace Z]

/-- A smooth chart realizing the membership predicate near a given point. -/
def BoundaryModelAt (K : Set X) (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X ModelSpace, x ∈ e.source ∧
    ContMDiffOn smoothModel smoothModel ∞ e e.source ∧ ContMDiffOn smoothModel smoothModel ∞ e.symm e.target ∧
    ∀ᶠ y in 𝓝 x, y ∈ K ↔ e y ∈ D

/-- Every frontier point of the region admits a chart with the same model. -/
def BoundaryModel (K : Set X) : Prop :=
  ∀ x ∈ frontier K, BoundaryModelAt smoothModel D K x

variable {smoothModel D} {K S : Set X} {L T : Set Y} {hypersurfaceModel : Set Z}

/-- Transport along a smooth local identification agreeing on the germ of the region. -/
theorem BoundaryModelAt.transport {x : X} (h : BoundaryModelAt smoothModel D K x)
    (f : OpenPartialHomeomorph X Z) (hx : x ∈ f.source)
    (hf : ContMDiffOn smoothModel smoothModel ∞ f f.source) (hi : ContMDiffOn smoothModel smoothModel ∞
      f.symm f.target)
    (hg : ∀ᶠ y in 𝓝 x, f y ∈ hypersurfaceModel ↔ y ∈ K) :
    BoundaryModelAt smoothModel D hypersurfaceModel (f x) := by
  obtain ⟨e, he, h₁, h₂, hm⟩ := h
  refine ⟨f.symm.trans e, ⟨f.map_source hx, ?_⟩, ?_, ?_, ?_⟩
  · change f.symm (f x) ∈ e.source
    rwa [f.left_inv hx]
  · change ContMDiffOn smoothModel smoothModel ∞ (e ∘ f.symm) (f.symm.trans e).source
    exact h₁.comp (hi.mono fun _ hz => hz.1) (fun _ hz => hz.2)
  · change ContMDiffOn smoothModel smoothModel ∞ (f ∘ e.symm) (f.symm.trans e).target
    exact hf.comp (h₂.mono fun _ hz => hz.1) (fun _ hz => hz.2)
  · rw [← f.map_nhds_eq hx]
    change ∀ᶠ y in 𝓝 x, f y ∈ hypersurfaceModel ↔ e (f.symm (f y)) ∈ D
    filter_upwards [hg, hm, f.eventually_left_inverse hx] with y hy hy' heq
    rw [heq]
    exact hy.trans hy'

namespace GluingChart

variable [T2Space X] [T2Space Y] [T2Space Z] {p : Map S T} (c : GluingChart p K L Z)

theorem boundaryModel (fl : ContMDiffOn smoothModel smoothModel ∞ c.left c.left.source)
    (il : ContMDiffOn smoothModel smoothModel ∞ c.left.symm c.left.target)
    (fr : ContMDiffOn smoothModel smoothModel ∞ c.right c.right.source)
    (ir : ContMDiffOn smoothModel smoothModel ∞ c.right.symm c.right.target)
    (hK : IsCompact K) (hL : IsCompact L) (hS : S ⊆ K) (hT : T ⊆ L)
    (hf : ∀ᶠ x in 𝓝ˢ S, x ∈ K ∨ p.partialHomeomorph x ∈ L)
    (bk : BoundaryModel smoothModel D K) (bl : BoundaryModel smoothModel D L) :
    BoundaryModel smoothModel D c.support := by
  intro z hz
  rw [c.frontier_eq hK hL hS hT hf] at hz
  rcases hz with ⟨x, ⟨hx, hs⟩, rfl⟩ | ⟨y, ⟨hy, ht⟩, rfl⟩
  · have hk := hK.isClosed.frontier_subset hx
    exact (bk x hx).transport c.left (c.first hk) fl il (c.left_germ hK hL x ⟨hk, hs⟩)
  · have hl := hL.isClosed.frontier_subset hy
    exact (bl y hy).transport c.right (c.second hl) fr ir (c.right_germ hK hL y ⟨hl, ht⟩)

end GluingChart

end Wormholes.Spatial.Germ
