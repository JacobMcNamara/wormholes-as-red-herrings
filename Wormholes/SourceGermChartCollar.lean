module

public import Wormholes.SourceGermChartImage

/-!
# Collar charts in product coordinates

The chart domain embeds into the cylinder by the given coordinates
and into the target by the ambient 𝓧-preserving local diffeomorphism. The induced partial
homeomorphism identifies their open images, even for an empty chart
domain. Only the values on those images are specified.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Chart

open CategoryTheory Set Topology

section

variable {U V W : Type*} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
  [Nonempty (V → W)] [Nonempty (W → V)]

/-- Identify two open images of the same space. The default functions
are used only outside the domain and codomain. -/
def betweenImages {f : U → V} {g : U → W} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) : OpenPartialHomeomorph V W where
  toFun := Function.extend f g Classical.ofNonempty
  invFun := Function.extend g f Classical.ofNonempty
  source := range f
  target := range g
  map_source' := by
    rintro _ ⟨x,rfl⟩
    rw [hf.injective.extend_apply]
    exact mem_range_self x
  map_target' := by
    rintro _ ⟨x,rfl⟩
    rw [hg.injective.extend_apply]
    exact mem_range_self x
  left_inv' := by
    rintro _ ⟨x,rfl⟩
    rw [hf.injective.extend_apply, hg.injective.extend_apply]
  right_inv' := by
    rintro _ ⟨x,rfl⟩
    rw [hg.injective.extend_apply, hf.injective.extend_apply]
  open_source := hf.isOpen_range
  open_target := hg.isOpen_range
  continuousOn_toFun := by
    rw [← image_univ, hf.isInducing.continuousOn_image_iff, Function.extend_comp hf.injective]
    exact hg.continuous.continuousOn
  continuousOn_invFun := by
    rw [← image_univ, hg.isInducing.continuousOn_image_iff, Function.extend_comp hg.injective]
    exact hf.continuous.continuousOn

end

universe u v h v' u' b
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {N : sources.XManifold} {K : Set N.base.space}
  {X : sources.GermRep} (p : Chart N K X)
  {B : Type b} [TopologicalSpace B] (e : N.base.space ≃ₜ ℝ × B)
  (hi : Function.Injective p.app.base.toFun)
  [Nonempty (ℝ × B → X.ambient.base.space)] [Nonempty (X.ambient.base.space → ℝ × B)]

def collar : OpenPartialHomeomorph (ℝ × B) X.ambient.base.space :=
  betweenImages (f := fun x : p.dom => e x.val) (g := p.app.base.toFun)
    (e.isOpenEmbedding.comp p.dom.isOpen.isOpenEmbedding_subtypeVal)
    (.of_continuous_injective_isOpenMap p.app.base.continuous hi p.app.base.etale.isOpenMap)

theorem collar_source (z : ℝ × B) :
    z ∈ (p.collar e hi).source ↔ e.symm z ∈ p.dom := by
  change z ∈ range (fun x : p.dom => e x.val) ↔ _
  constructor
  · rintro ⟨x,rfl⟩
    rw [e.symm_apply_apply]
    exact x.property
  · exact fun h => ⟨⟨e.symm z,h⟩,e.apply_symm_apply z⟩

theorem collar_target : (p.collar e hi).target = range p.app.base.toFun := rfl

theorem collar_apply (x : p.dom) : p.collar e hi (e x.val) = p.app.base x :=
  (e.injective.comp (Subtype.val_injective (p := fun x => x ∈ p.dom))).extend_apply
    p.app.base.toFun Classical.ofNonempty x

theorem collar_image {D : Set (ℝ × B)} (h : e ⁻¹' D ⊆ p.dom) :
    p.collar e hi '' D = p.imageSet (e ⁻¹' D) := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    have hs : e.symm z ∈ e ⁻¹' D := by rwa [mem_preimage, e.apply_symm_apply]
    let x : p.dom := ⟨e.symm z,h hs⟩
    refine ⟨x,hs,(p.collar_apply e hi x).symm.trans ?_⟩
    exact congrArg (p.collar e hi) (e.apply_symm_apply z)
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨e x.val,hx,p.collar_apply e hi x⟩

end Wormholes.Source.SmoothStack.GermRep.Chart
