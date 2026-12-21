module

public import Wormholes.GermJointAtlas
public import Wormholes.GermRuleEtale

/-!
# Smooth structures assembled from copies of one manifold

Transport the atlas along open embeddings with jointly surjective
images. Smoothness of each transition on its own domain suffices.
This applies to arbitrary translates of a local collar.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.CoverAtlas

open Set IsManifold
open scoped Manifold ContDiff

variable {ι X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
  (ModelSpace : Type*) [TopologicalSpace ModelSpace] [ChartedSpace ModelSpace X]
  (l : ι → OpenPartialHomeomorph X Z)
  (cover : ∀ z, ∃ i, z ∈ (l i).target)

@[instance_reducible] def charts : ChartedSpace ModelSpace Z where
  atlas := {e | ∃ i, ∃ c ∈ atlas ModelSpace X, e = (l i).symm.trans c}
  chartAt z := let a := l (cover z).choose
               a.symm.trans (chartAt ModelSpace (a.symm z))
  mem_chart_source z := ⟨(cover z).choose_spec, mem_chart_source ModelSpace _⟩
  chart_mem_atlas z := ⟨(cover z).choose, _, chart_mem_atlas ModelSpace _, rfl⟩

variable {ModelSpace} {VectorSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) [IsManifold smoothModel ∞ X]
  (overlap : ∀ i j, ContMDiffOn smoothModel smoothModel ∞ ((l i).trans (l j).symm)
    ((l i).trans (l j).symm).source)

include overlap in
theorem manifold :
    letI := charts ModelSpace l cover
    IsManifold smoothModel ∞ Z := by
  let _ := charts ModelSpace l cover
  refine { compatible := ?_ }
  rintro _ _ ⟨i, c, hc, rfl⟩ ⟨j, d, hd, rfl⟩
  simp only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_assoc]
  have h := symm_trans_trans_mem_contDiffGroupoid_of_contMDiffOn
    (subset_maximalAtlas hc) (subset_maximalAtlas hd) (overlap i j) (overlap j i)
  rwa [OpenPartialHomeomorph.trans_assoc (l i)] at h

include overlap in
def patch (i : ι) :
    letI := charts ModelSpace l cover
    PartialDiffeomorph smoothModel smoothModel X Z ∞ := by
  let _ := charts ModelSpace l cover
  have _ : IsManifold smoothModel ∞ Z := manifold l cover smoothModel overlap
  have hs := JointAtlas.smooth_of_charts smoothModel (l i)
    fun x => ⟨i, _, chart_mem_atlas ModelSpace x, rfl⟩
  exact { __ := l i
          contMDiffOn_toFun := hs.1
          contMDiffOn_invFun := hs.2 }

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ModelSpace Y]

omit [IsManifold smoothModel ∞ X] in
/-- Local invertibility of a map can be tested after an étale map
through a chosen preimage point. -/
theorem etale_of_lift [ChartedSpace ModelSpace Z] {k : Z → Y} {i : X → Z} {f : X → Y} {x : X}
    (hi : IsLocalDiffeomorphAt smoothModel smoothModel ∞ i x)
    (hf : IsLocalDiffeomorph smoothModel smoothModel ∞ f) (he : ∀ y, k (i y) = f y) :
    IsLocalDiffeomorphAt smoothModel smoothModel ∞ k (i x) := by
  apply Rule.etale_congr (hi.localInverse_isLocalDiffeomorphAt.comp smoothModel _ (hf _))
  filter_upwards [hi.localInverse_eventuallyEq_right] with y hy
  exact (he (hi.localInverse y)).symm.trans (congrArg k hy)

end Wormholes.Spatial.Germ.CoverAtlas
