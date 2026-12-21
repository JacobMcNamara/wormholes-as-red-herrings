module

public import Wormholes.SourceOpenCover

/-!
# Open embeddings on the smooth site

An injective local diffeomorphism is a monomorphism. Any arrow landing
inside its image factors uniquely through it, since the pointwise lift
agrees locally with a smooth inverse branch.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ.Spacetime

open CategoryTheory Filter
open scoped Manifold ContDiff Topology

universe u v h

variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace} {X Y Z :
    Spacetime.{u} smoothModel}

theorem open_range (f : X ⟶ Y) : IsOpen (Set.range f.toFun) := f.etale.isOpen_range

theorem mono_of_injective (f : X ⟶ Y) (hf : Function.Injective f.toFun) : Mono f where
  right_cancellation {W} _ _ h :=
    hom_ext fun x => hf (congrArg (fun a : W ⟶ Y => a x) h)

theorem lift_of_range (f : X ⟶ Y) (hf : Function.Injective f.toFun) (g : Z ⟶ Y)
    (hg : ∀ z, g z ∈ Set.range f.toFun) : ∃ k : Z ⟶ X, k ≫ f = g := by
  let k : Z.space → X.space := fun z => (hg z).choose
  have hk (z : Z.space) : f (k z) = g z := (hg z).choose_spec
  refine ⟨⟨k,?_⟩,hom_ext hk⟩
  intro z
  let a := f.etale (k z)
  have he : IsLocalDiffeomorphAt smoothModel smoothModel ∞ a.localInverse (g z) := by
    rw [← hk z]
    exact a.localInverse_isLocalDiffeomorphAt
  apply Rule.etale_congr ((g.etale z).comp smoothModel _ he)
  have hr : f.toFun ∘ a.localInverse =ᶠ[𝓝 (g z)] id := by
    rw [← hk z]
    exact a.localInverse_eventuallyEq_right
  filter_upwards [(g.continuous.tendsto z).eventually hr] with y hy
  exact hf (hy.trans (hk y).symm)

theorem isIso_of_bijective (f : X ⟶ Y) (hf : Function.Bijective f.toFun) : IsIso f := by
  let : Mono f := mono_of_injective f hf.1
  obtain ⟨g,hg⟩ := lift_of_range f hf.1 (𝟙 Y) hf.2
  refine ⟨⟨g, (cancel_mono f).mp ?_, hg⟩⟩
  rw [Category.assoc,hg,Category.comp_id,Category.id_comp]

end Wormholes.Spatial.Germ.Spacetime
