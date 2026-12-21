module

public import Wormholes.SourceThermal
public import Wormholes.SourceZetaEquiv
public import Wormholes.CategoricalReconstruction

/-!
# Reconstruction on the geometric bordism category

Apply the categorical theorem to the category constructed by
wiring compact subsets and the cylinders constructed by local
translation and subdivision. The original function is recovered
on every closed presentation.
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

local notation "reversesArrow" => unitaryStructure.reverses


variable [LocallyCompactSpace ModelSpace]


universe y z s₀
variable {translations} {structureTopology : sources.XStructureTopology} {mapTopology :
  sources.XLocalDiffeomorphTopology} {ζ : ∀ m, sources.XStructureOnClosed m → ℂ}
  (hg : structureTopology.ContinuousDescent.{u,v,h,v',u',w} mapTopology)
    (hc : translations.ContinuousTranslations mapTopology)
  (hζ : unitaryStructure.Axioms structureTopology ζ)

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

/-- All three parts of the categorical conclusion, with its fiber
functor on the W*-Cauchy completion. -/
theorem reconstruction :
    letI := unitaryStructure.closedTopology structureTopology
    let ht := thermal hg hc
    let Z := hζ.categorical.partition
    translations.cylinders.Realization.{y,s₀} ht Z ∧ translations.cylinders.Reconstruction.{y,z} ht Z := by
  let _ := unitaryStructure.closedTopology structureTopology
  exact Wormholes.UnitaryBordism.Cylinders.theorem_1_1 translations.cylinders (thermal hg hc)
    hζ.categorical

theorem partition_apply_original (m : sources.ClosedXManifold) :
    letI := unitaryStructure.closedTopology structureTopology
    hζ.categorical.partition.ζ (ofPresentation (reversesArrow) m) = ζ m.1 m.2 :=
  hζ.zetaOnClasses_apply m

end UnitaryStructure.Translations
end Wormholes.Source.SmoothStack
