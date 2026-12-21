module

public import Wormholes.SourceTraceComponentsVariation
public import Wormholes.SourceLocalRecovery

/-!
# Variation of the extended translation action

Testing the time dependence of local 𝓧-isomorphisms near the zero
slice suffices for all translations of the extended 𝓧-manifold. For order
zero the joint continuity on points follows from the time coordinates.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.TranslationRelation

open CategoryTheory Filter Set Wormholes.Spatial.Germ EnrichedXLocalDiffeomorphTopology
open scoped Topology ContDiff

universe u v h u' v' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {M : Spacetime.{u} smoothModel}
    {c : M.ProductTimeCoordinate SpatialFactor}
  {N : sources.XManifold} {i : N.base ⟶ M} (translations : TranslationRelation (sources := sources) c N i)
  {mapTopology : sources.EnrichedXLocalDiffeomorphTopology} {k : ℕ∞}

/-- Only a test neighborhood of each point of the slice, and only translations
near zero, enter this condition on the local action. -/
def VariesNearZeroSlice (mapTopology : sources.EnrichedXLocalDiffeomorphTopology) (k : ℕ∞) : Prop :=
  ∀ x : N.base.space, i x ∈ c.coordinates ⁻¹' Cylinder.zero SpatialFactor →
    ∃ (U : sources.XManifold) (a : U ⟶ N) (_ : x ∈ range a.base.toFun) (f : ℝ → (U ⟶ N)),
      mapTopology.VariesAt k f 0 ∧ ∀ᶠ s in 𝓝 0, translations.Translates s a (f s)

theorem locallyVaries_extend (h : c.coordinates ⁻¹' Cylinder.zero SpatialFactor ⊆ range i.toFun)
    (hd : translations.VariesNearZeroSlice mapTopology k) : mapTopology.LocallyVaries k (translations.extend
      h).timeTranslation := by
  intro t x
  let r := (c.coordinates x).1
  let z := c.coordinates.symm (0,(c.coordinates x).2)
  have hz : z ∈ c.coordinates ⁻¹' Cylinder.zero SpatialFactor := by
    rw [mem_preimage, show c.coordinates z = _ from c.coordinates.apply_symm_apply _]
    rfl
  obtain ⟨y,hy⟩ := h hz
  obtain ⟨U,a,⟨u,hu⟩,f,hf,hs⟩ := hd y (hy.symm ▸ hz)
  refine ⟨U,a ≫ translations.leg h r,⟨u,?_⟩,?_⟩
  · change (translations.leg h r).base (a.base u) = x
    rw [hu,translations.leg_base,Spacetime.ProductTimeCoordinate.translate,Spacetime.comp_apply,hy]
    apply c.coordinates.injective
    rw [c.coord,show c.coordinates z = _ from c.coordinates.apply_symm_apply _,add_zero]
  · have hsub : ContDiff ℝ k (fun s : ℝ => s - t) := contDiff_id.sub contDiff_const
    have hf' : mapTopology.VariesAt k f (t-t) := by rwa [sub_self]
    refine ((hf'.reparam (r := fun s => s - t) hsub).comp (VariesAt.const (translations.leg h (t+r)))).congr ?_
    have hzero : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := by
      simpa only [sub_self] using hsub.continuous.tendsto t
    filter_upwards [hzero.eventually hs] with s he
    change f (s-t) ≫ translations.leg h (t+r) = (a ≫ translations.leg h r) ≫ translations.timeTranslation h s
    rw [Category.assoc, translations.leg_timeTranslation]
    exact (translations.leg_agree h (by rw [add_sub_add_right_eq_sub]; exact he)).symm

/-- At joint order zero it is enough to check continuity of the full
arrows. The local coordinate relation controls evaluation on points. -/
theorem variesNearZeroSlice_zero_of_continuous (hi : Function.Injective i.toFun)
    (hd : letI := mapTopology.hom
      ∀ x : N.base.space, i x ∈ c.coordinates ⁻¹' Cylinder.zero SpatialFactor →
        ∃ (U : sources.XManifold) (a : U ⟶ N) (_ : x ∈ range a.base.toFun) (f : ℝ → (U ⟶ N))
          (W : Set ℝ) (_ : W ∈ 𝓝 0), ContinuousOn f W ∧ ∀ s ∈ W, translations.Translates s a (f s)) :
    translations.VariesNearZeroSlice mapTopology 0 := by
  let _ := mapTopology.hom
  intro x hx
  obtain ⟨U,a,hx,f,W,hw,hf,hs⟩ := hd x hx
  refine ⟨U,a,hx,f,?_,Eventually.mono hw hs⟩
  rw [variesAt_zero_iff]
  refine ⟨W,hw,hf,?_⟩
  have emb : Topology.IsEmbedding i.toFun :=
    (i.etale.isLocalHomeomorph.isOpenEmbedding_of_injective hi).isEmbedding
  rw [emb.continuousOn_iff]
  let u := fun z : ℝ × U.base.space => c.coordinates (i (a.base z.2))
  have hu : Continuous u := c.coordinates.continuous.comp (i.continuous.comp
    (a.base.continuous.comp continuous_snd))
  have hc : Continuous (fun z : ℝ × U.base.space => c.coordinates.symm (z.1+(u z).1,(u z).2)) :=
    c.coordinates.symm.continuous.comp ((continuous_fst.add hu.fst).prodMk hu.snd)
  apply hc.continuousOn.congr
  intro z hz
  apply c.coordinates.injective
  have he : c.timeTranslation z.1 (i (a.base z.2)) = i ((f z.1).base z.2) :=
    congrArg (fun m : U.base ⟶ M => m z.2) (translations.base (hs z.1 hz.1))
  change c.coordinates (i ((f z.1).base z.2)) = _
  rw [← he, c.coord, c.coordinates.apply_symm_apply]

end Wormholes.Source.SmoothStack.TranslationRelation
