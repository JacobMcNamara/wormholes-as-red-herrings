module

public import Wormholes.GermRuleEtale
public import Wormholes.GermTimeTranslation

/-!
# Translation in the local diffeomorphism rule

The inverse translation has the same regularity on the entire
ambient cylinder, including neighborhoods of both ends.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open scoped Manifold ContDiff

variable {VectorSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {ModelSpace : Type*} [TopologicalSpace ModelSpace] (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace)
  (B : Type*) [TopologicalSpace B] [ChartedSpace ModelSpace B]

local notation "productModel" => ModelWithCorners.prod (𝓘(ℝ, ℝ)) smoothModel

def timeTranslationDiffeomorph (a : ℝ) : Diffeomorph productModel productModel (ℝ × B) (ℝ × B) ∞ where
  toFun := timeTranslation B a
  invFun := timeTranslation B (-a)
  left_inv := timeTranslation_left_inv B a
  right_inv := timeTranslation_right_inv B a
  contMDiff_toFun := timeTranslation_contMDiff smoothModel B a
  contMDiff_invFun := timeTranslation_contMDiff smoothModel B (-a)

theorem timeTranslation_etale (a : ℝ) (x : ℝ × B) :
    IsLocalDiffeomorphAt productModel productModel ∞ (timeTranslation B a) x :=
  (timeTranslationDiffeomorph smoothModel B a).isLocalDiffeomorph x

theorem timeTranslation_adm {D : Type*} (X : D → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ModelSpace (X i)] {i : D} (a : ℝ) (x : ℝ × X i) :
    (Rule.etale productModel (fun j => ℝ × X j)).adm (timeTranslation (X i) a) x :=
  timeTranslation_etale smoothModel (X i) a x

end Wormholes.Spatial.Germ.Cylinder
