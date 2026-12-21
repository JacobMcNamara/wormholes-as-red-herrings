module

public import Wormholes.SourceShortCylinderFamily
public import Wormholes.SourceContinuityOfGluing

/-!
# One compact cover for the whole family of short cylinders

Use [0,1] × Bᵢ for component i at all positive times in the chosen
interval. After passing to the ket, the Bᵢ end corresponds to u = 1
and the conjugate end to u = 0. The incidence maps are fixed even
as the cylinder parameter varies.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial
open GermRep GermRep.Bordism Outward

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {boundaryModel : Set ModelSpace}


namespace UnitaryStructure.Translations

open Filter
open scoped Topology
variable {unitaryStructure : UnitaryStructure.{u,v,h,v',u',w} sources boundaryModel}
  {B D : unitaryStructure.Boundaries} {s t : ℝ} (translations : unitaryStructure.Translations)


open Set LocalTimeTranslations
variable {mapTopology : sources.XLocalDiffeomorphTopology}
local notation "forgetHermitian" => unitaryStructure.forgetHermitian


variable {translations}

namespace ShortCylinderFamily

variable (h : translations.ShortCylinderFamily mapTopology B t)

def fixedParameters : h.regionFamily.FixedParameters where
  domain i :=
    let _ := isCompact_iff_compactSpace.mp ((forgetHermitian).obj (B.piece i)).compact
    CompHaus.of (UnitIntervalProduct ((forgetHermitian).obj (B.piece i)).germRep.carrier)
  coord i s := by
    let _ := isCompact_iff_compactSpace.mp ((forgetHermitian).obj (B.piece i)).compact
    exact (h.short s i).param
  continuous i := by
    let _ := isCompact_iff_compactSpace.mp ((forgetHermitian).obj (B.piece i)).compact
    exact continuous_param (translations := (translations.localAction (B.piece i)).action) (fun s => h.short s i)
  boundaryPoints j := by
    cases j with
    | inl i => exact (translations.localAction (B.piece i)).action.timeLevel ⟨1,right_mem_Icc.mpr zero_le_one⟩
    | inr i => exact (translations.localAction (B.piece i)).action.timeLevel ⟨0,left_mem_Icc.mpr zero_le_one⟩
  boundaryPoints_eq j s := by
    cases j with
    | inl i =>
      let _ := isCompact_iff_compactSpace.mp ((forgetHermitian).obj (B.piece i)).compact
      exact (h.short s i).at_finish
    | inr i =>
      let _ := isCompact_iff_compactSpace.mp ((forgetHermitian).obj (B.piece i)).compact
      exact (h.short s i).at_start

end ShortCylinderFamily
end UnitaryStructure.Translations
end Wormholes.Source.SmoothStack
