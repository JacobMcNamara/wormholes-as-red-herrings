module

public import Wormholes.GermLocal
public import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Smooth representatives of neighborhood germs

Smoothness is required on a neighborhood of each point of the distinguished
subsets, in both directions. The entire domain of a representative need not
be smooth.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ.Map

open Filter Set
open scoped Manifold ContDiff Topology

variable {VectorSpace F G : Type*}
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ModelSpace H' H'' : Type*}
  [TopologicalSpace ModelSpace] [TopologicalSpace H'] [TopologicalSpace H'']
  (smoothModel₁ : ModelWithCorners ℝ VectorSpace ModelSpace) (smoothModel₂ : ModelWithCorners ℝ F H')
  (smoothModel₃ : ModelWithCorners ℝ G H'')
  {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace ModelSpace X] [ChartedSpace H' Y] [ChartedSpace H'' Z]
  {S : Set X} {T : Set Y} {U : Set Z}

/-- A neighborhood-germ representative is smooth if its map and inverse
are smooth throughout neighborhoods of their respective distinguished sets. -/
structure Smooth (f : Map S T) : Prop where
  forward : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ContMDiffAt smoothModel₁ smoothModel₂ ∞ f.partialHomeomorph y
  inverse : ∀ y ∈ T, ∀ᶠ z in 𝓝 y, ContMDiffAt smoothModel₂ smoothModel₁ ∞ f.partialHomeomorph.symm z

variable {smoothModel₁ smoothModel₂ smoothModel₃}

/-- Smoothness is independent of the neighborhood representative. -/
theorem Smooth.congr {f g : Map S T} (hf : Smooth smoothModel₁ smoothModel₂ f) (h : f.EquivOn g) :
    Smooth smoothModel₁ smoothModel₂ g where
  forward x hx := by
    filter_upwards [hf.forward x hx, (h x hx).eventually_nhds] with y hy he
    exact hy.congr_of_eventuallyEq (EventuallyEq.symm he)
  inverse y hy := by
    filter_upwards [hf.inverse y hy, (symm_congr h y hy).eventually_nhds] with z hz he
    exact hz.congr_of_eventuallyEq (EventuallyEq.symm he)

/-- Equivalent germs have the same smoothness condition. -/
theorem EquivOn.smooth_iff {f g : Map S T} (h : f.EquivOn g) :
    Smooth smoothModel₁ smoothModel₂ f ↔ Smooth smoothModel₁ smoothModel₂ g :=
  ⟨fun hf => hf.congr h, fun hg => hg.congr h.symm⟩

/-- The identity neighborhood germ is smooth. -/
theorem smooth_refl (smoothModel₁ : ModelWithCorners ℝ VectorSpace ModelSpace) (S : Set X) :
    Smooth smoothModel₁ smoothModel₁ (refl S) where
  forward _ _ := Eventually.of_forall fun _ => contMDiffAt_id
  inverse _ _ := Eventually.of_forall fun _ => contMDiffAt_id

/-- Inverting a smooth neighborhood germ preserves smoothness. -/
theorem Smooth.symm {f : Map S T} (hf : Smooth smoothModel₁ smoothModel₂ f) :
    Smooth smoothModel₂ smoothModel₁ f.symm where
  forward := hf.inverse
  inverse := hf.forward

/-- Composition of smooth neighborhood germs is smooth. -/
theorem Smooth.trans {f : Map S T} {g : Map T U}
    (hf : Smooth smoothModel₁ smoothModel₂ f) (hg : Smooth smoothModel₂ smoothModel₃ g) :
      Smooth smoothModel₁ smoothModel₃ (f.trans g) where
  forward x hx := by
    filter_upwards [hf.forward x hx,
      (f.partialHomeomorph.continuousAt (f.source hx)).tendsto.eventually (hg.forward _ (f.maps hx))]
      with y hfy hgy
    exact hgy.comp y hfy
  inverse z hz := by
    filter_upwards [hg.inverse z hz,
      (g.partialHomeomorph.continuousAt_symm (g.target hz)).tendsto.eventually (hf.inverse _ (g.back hz))]
      with y hgy hfy
    exact hfy.comp y hgy

/-- The forward map is smooth on an open neighborhood inside its source. -/
theorem Smooth.open_source {f : Map S T} (hf : Smooth smoothModel₁ smoothModel₂ f) :
    ∃ V : Set X, IsOpen V ∧ S ⊆ V ∧ V ⊆ f.partialHomeomorph.source ∧ ContMDiffOn smoothModel₁ smoothModel₂
      ∞ f.partialHomeomorph V := by
  obtain ⟨V, hSV, hV, hsub⟩ := exists_open_set_nhds
    (U := f.partialHomeomorph.source ∩ {x | ContMDiffAt smoothModel₁ smoothModel₂ ∞ f.partialHomeomorph x})
    (fun x hx => inter_mem (f.partialHomeomorph.open_source.mem_nhds (f.source hx)) (hf.forward x hx))
  exact ⟨V, hV, hSV, fun x hx => (hsub hx).1,
    fun x hx => (hsub hx).2.contMDiffWithinAt⟩

/-- The inverse is smooth on an open neighborhood inside the target. -/
theorem Smooth.open_target {f : Map S T} (hf : Smooth smoothModel₁ smoothModel₂ f) :
    ∃ V : Set Y, IsOpen V ∧ T ⊆ V ∧ V ⊆ f.partialHomeomorph.target ∧ ContMDiffOn smoothModel₂ smoothModel₁
      ∞ f.partialHomeomorph.symm V :=
  hf.symm.open_source

/-- Smoothness of a germ is equivalent to smoothness on open neighborhoods
of its two distinguished subsets, contained in the representative domains. -/
theorem smooth_iff_exists_open {f : Map S T} : Smooth smoothModel₁ smoothModel₂ f ↔
    (∃ V : Set X, IsOpen V ∧ S ⊆ V ∧ V ⊆ f.partialHomeomorph.source ∧ ContMDiffOn smoothModel₁ smoothModel₂
      ∞ f.partialHomeomorph V) ∧
    (∃ W : Set Y, IsOpen W ∧ T ⊆ W ∧ W ⊆ f.partialHomeomorph.target ∧ ContMDiffOn smoothModel₂ smoothModel₁
      ∞ f.partialHomeomorph.symm W) := by
  refine ⟨fun hf => ⟨hf.open_source, hf.open_target⟩, ?_⟩
  rintro ⟨⟨V, hV, hSV, _, hf⟩, ⟨W, hW, hTW, _, hg⟩⟩
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · filter_upwards [hV.mem_nhds (hSV hx)] with z hz
    exact hf.contMDiffAt (hV.mem_nhds hz)
  · filter_upwards [hW.mem_nhds (hTW hy)] with z hz
    exact hg.contMDiffAt (hW.mem_nhds hz)

end Wormholes.Spatial.Germ.Map
