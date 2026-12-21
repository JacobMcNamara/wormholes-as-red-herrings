module

public import Wormholes.SourceMapSpaces

/-!
# Continuous families of 𝓧-preserving local diffeomorphisms in the quotient construction

This auxiliary construction of S¹_β × B via a quotient assumes topologies
with jointly continuous composition. `VariesAt k` requires continuity
of the family in this topology and Cᵏ dependence of the underlying
map on parameter and point on a neighborhood of the parameter.
`LocallyVaries` permits a separate neighborhood of each point.

Theorem 1.1 uses `XLocalDiffeomorphTopology` for the germs of time
translations. The field `comp` below is specific to this auxiliary
argument. `localMaps` forgets it.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Filter Set TopologicalSpace Wormholes.Spatial.Germ GermRep
open scoped Manifold ContDiff Topology

universe u v h u' v'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {X Y Z : sources.XManifold}

/-- Topologies on the 𝓧-preserving local diffeomorphisms with
jointly continuous composition. -/
structure EnrichedXLocalDiffeomorphTopology (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) where
  hom : ∀ X Y : sources.XManifold, TopologicalSpace (X ⟶ Y)
  comp : letI := hom
    ∀ X Y Z : sources.XManifold, Continuous (fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)

/-- A topologically enriched presentation gives this data by forgetting
the continuity proof for composition. -/
def EnrichedXLocalDiffeomorphTopology.localMaps (mapTopology : sources.EnrichedXLocalDiffeomorphTopology) :
    sources.XLocalDiffeomorphTopology := ⟨mapTopology.hom⟩

namespace EnrichedXLocalDiffeomorphTopology

def VariesAt (τ : EnrichedXLocalDiffeomorphTopology sources) (k : ℕ∞) (f : ℝ → (X ⟶ Y)) (t : ℝ) : Prop :=
  letI := τ.hom
  ∃ W ∈ 𝓝 t, ContinuousOn f W ∧
    ContMDiffOn (𝓘(ℝ).prod smoothModel) smoothModel k (fun z : ℝ × X.base.space => (f z.1).base z.2) (W ×ˢ univ)

variable {τ : EnrichedXLocalDiffeomorphTopology sources} {k : ℕ∞} {f f' : ℝ → (X ⟶ Y)}
  {g : ℝ → (Y ⟶ Z)} {t : ℝ}

theorem variesAt_zero_iff :
    letI := τ.hom
    τ.VariesAt 0 f t ↔ ∃ W ∈ 𝓝 t, ContinuousOn f W ∧
      ContinuousOn (fun z : ℝ × X.base.space => (f z.1).base z.2) (W ×ˢ univ) := by
  let _ := τ.hom
  simp only [VariesAt, WithTop.coe_zero, contMDiffOn_zero_iff]

theorem VariesAt.const (a : X ⟶ Y) : τ.VariesAt k (fun _ => a) t := by
  let _ := τ.hom
  refine ⟨univ,univ_mem,continuousOn_const,?_⟩
  exact ((a.base.etale.contMDiff.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).comp
    contMDiff_snd).contMDiffOn

theorem VariesAt.comp (hf : τ.VariesAt k f t) (hg : τ.VariesAt k g t) :
    τ.VariesAt k (fun s => f s ≫ g s) t := by
  let _ := τ.hom
  obtain ⟨U,hu,h₁,h₂⟩ := hf
  obtain ⟨V,hv,h₃,h₄⟩ := hg
  refine ⟨U ∩ V,inter_mem hu hv,?_,?_⟩
  · exact (τ.comp X Y Z).comp_continuousOn
      ((h₁.mono inter_subset_left).prodMk (h₃.mono inter_subset_right))
  · exact h₄.comp (contMDiffOn_fst.prodMk (h₂.mono
      (Set.prod_mono inter_subset_left Subset.rfl))) (fun _ hx => ⟨hx.1.2,mem_univ _⟩)

theorem VariesAt.congr (hf : τ.VariesAt k f t) (h : f =ᶠ[𝓝 t] f') :
    τ.VariesAt k f' t := by
  let _ := τ.hom
  obtain ⟨U,hu,h₁,h₂⟩ := hf
  let V := U ∩ {s | f s = f' s}
  have hv : V ∈ 𝓝 t := inter_mem hu h
  refine ⟨V,hv,(h₁.mono inter_subset_left).congr (fun _ hx => hx.2.symm),?_⟩
  refine (h₂.mono (Set.prod_mono inter_subset_left Subset.rfl)).congr ?_
  intro z hz
  exact congrArg (fun a : X ⟶ Y => a.base z.2) hz.1.2.symm

theorem VariesAt.reparam {r : ℝ → ℝ} (hf : τ.VariesAt k f (r t)) (hr : ContDiff ℝ k r) :
    τ.VariesAt k (fun s => f (r s)) t := by
  let _ := τ.hom
  obtain ⟨U,hu,h₁,h₂⟩ := hf
  refine ⟨r ⁻¹' U,hr.continuous.continuousAt.preimage_mem_nhds hu,?_,?_⟩
  · exact h₁.comp hr.continuous.continuousOn (fun _ hx => hx)
  · exact h₂.comp ((hr.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun _ hx => hx)

/-- Test regularity on an arbitrary open 𝓧-neighborhood of each point. -/
def LocallyVaries (τ : EnrichedXLocalDiffeomorphTopology sources) (k : ℕ∞) (f : ℝ → (X ⟶ Y)) : Prop :=
  ∀ (t : ℝ) (x : X.base.space), ∃ (U : sources.XManifold) (i : U ⟶ X),
    x ∈ range i.base.toFun ∧ τ.VariesAt k (fun s => i ≫ f s) t

theorem LocallyVaries.pre_open (hf : τ.LocallyVaries k f) (a : Z ⟶ X)
    (t : ℝ) (z : Z.base.space) :
    ∃ U : Opens Z.base.space, z ∈ U ∧
      τ.VariesAt k (fun s => enter Z U ≫ a ≫ f s) t := by
  obtain ⟨T,i,⟨x,hx⟩,hi⟩ := hf t (a.base z)
  obtain ⟨U,hU,b,hb⟩ := Spacetime.local_factor _ _ hx
  obtain ⟨c,⟨_,hc⟩,_⟩ := factor_base (enter Z U ≫ a) i b hb
  refine ⟨U,hU,((VariesAt.const c).comp hi).congr ?_⟩
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [← Category.assoc,hc,Category.assoc]

theorem LocallyVaries.on_open (hf : τ.LocallyVaries k f) (t : ℝ) (x : X.base.space) :
    ∃ U : Opens X.base.space, x ∈ U ∧ τ.VariesAt k (fun s => enter X U ≫ f s) t := by
  simpa only [Category.id_comp] using hf.pre_open (𝟙 X) t x

theorem LocallyVaries.pre (hf : τ.LocallyVaries k f) (a : Z ⟶ X) :
    τ.LocallyVaries k (fun s => a ≫ f s) := by
  intro t z
  obtain ⟨U,hU,hu⟩ := hf.pre_open a t z
  exact ⟨_,enter Z U,⟨⟨z,hU⟩,rfl⟩,hu⟩

theorem LocallyVaries.reparam (hf : τ.LocallyVaries k f) {r : ℝ → ℝ} (hr : ContDiff ℝ k r) :
    τ.LocallyVaries k (fun s => f (r s)) := by
  intro t x
  obtain ⟨U,i,hi,h⟩ := hf (r t) x
  exact ⟨U,i,hi,h.reparam hr⟩

end EnrichedXLocalDiffeomorphTopology
end Wormholes.Source.SmoothStack
