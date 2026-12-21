module

public import Wormholes.GermSmooth
public import Wormholes.GermCylinder
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Smooth normal reflection on a cylinder
-/

@[expose] public section

namespace Wormholes.Spatial.Germ.Cylinder

open Filter
open scoped Manifold ContDiff

variable {VectorSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {ModelSpace : Type*} [TopologicalSpace ModelSpace] (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace)
  (X : Type*) [TopologicalSpace X] [ChartedSpace ModelSpace X]

/-- Normal reflection is globally smooth for the product manifold model. -/
theorem reflection_contMDiff :
    ContMDiff ((𝓘(ℝ, ℝ)).prod smoothModel) ((𝓘(ℝ, ℝ)).prod smoothModel) ∞ (reflection X).partialHomeomorph := by
  have hn : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => -t) :=
    contDiff_neg.contMDiff
  have he : ((reflection X).partialHomeomorph : ℝ × X → ℝ × X) = fun p => (-p.1, p.2) :=
    funext (reflection_apply X)
  rw [he]
  exact (hn.comp contMDiff_fst).prodMk contMDiff_snd

/-- The inverse normal reflection is globally smooth as well. -/
theorem reflection_symm_contMDiff :
    ContMDiff ((𝓘(ℝ, ℝ)).prod smoothModel) ((𝓘(ℝ, ℝ)).prod smoothModel) ∞
      (reflection X).partialHomeomorph.symm := by
  have he : ((reflection X).partialHomeomorph.symm : ℝ × X → ℝ × X) = (reflection X).partialHomeomorph := by
    funext p
    rw [reflection_symm_apply, reflection_apply]
  rw [he]
  exact reflection_contMDiff smoothModel X

/-- Reflection defines a smooth neighborhood germ along the zero section
of a cylinder over an arbitrary real charted manifold. -/
theorem reflection_smooth :
    Map.Smooth ((𝓘(ℝ, ℝ)).prod smoothModel) ((𝓘(ℝ, ℝ)).prod smoothModel) (reflection X) where
  forward _ _ := Eventually.of_forall fun _ => (reflection_contMDiff smoothModel X).contMDiffAt
  inverse _ _ := Eventually.of_forall fun _ => (reflection_symm_contMDiff smoothModel X).contMDiffAt

end Wormholes.Spatial.Germ.Cylinder
