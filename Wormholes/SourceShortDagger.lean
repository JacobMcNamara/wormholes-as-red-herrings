module

public import Wormholes.SourceTranslationData

/-!
# Hermitian reflection of cylinders with any finite boundary

One common upper bound on β suffices, even when the actions
and their neighborhoods have been chosen independently.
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

local notation "sourceConjugation" => unitaryStructure.conjugation
local notation "bordismCategory" => unitaryStructure.category
local notation "reversesArrow" => unitaryStructure.reverses


theorem reflects (B : unitaryStructure.Boundaries) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : translations.Short B t, ∀ i,
      ((shortCylinders h).part i).Reverses sourceConjugation (unitaryStructure.hermitian.germ (B.piece i)) := by
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : B.Index,
      ∀ h : (translations.localAction (B.piece i)).action.Short t,
        (Slice.TranslationCollar.shortCylinder h).Reverses sourceConjugation (unitaryStructure.hermitian.germ
          (B.piece i)) :=
    eventually_all.mpr fun i => Slice.TranslationCollar.reverses (translations.reverse (B.piece i))
  exact he.mono fun _ ht h i => ht i (h i)

theorem self_adjoint [LocallyCompactSpace ModelSpace] (B : unitaryStructure.Boundaries) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : translations.Short B t,
      dagger unitaryStructure.data (bordismCategory).hermitianLaws (bordismCategory).regionConjugation
        (shortArrow h) = shortArrow h := by
  filter_upwards [translations.reflects B] with t ht
  intro h
  let a := shortCylinders h
  choose f hf hg using ht h
  have hr := rep_dagger unitaryStructure.forgetHermitian sourceConjugation unitaryStructure.data
    unitaryStructure.hermitian.bar_inclusion unitaryStructure.hermitian.reverseArrowOfTime_inclusion
    (bordismCategory).hermitianLaws (a.rep (reversesArrow))
  rw [unitaryStructure.reflection_eq] at hr
  symm
  apply (a.rep (reversesArrow)).iso hr (a.parts.barIso a.parts sourceConjugation f)
  · funext i
    change ((a.part i).incomingMap ≫ a.parts.leg i) ≫ (a.parts.barIso a.parts sourceConjugation f).hom =
      (unitaryStructure.hermitian.germ (B.piece i)).hom ≫ (sourceConjugation).germBar.map
        ((a.part i).outgoingMap ≫ a.parts.leg i)
    rw [Category.assoc,Pieces.leg_barIso,← Category.assoc]
    erw [hf i,Category.assoc,← (sourceConjugation).germBar.map_comp]
    rfl
  · funext i
    change ((a.part i).outgoingMap ≫ a.parts.leg i) ≫ (a.parts.barIso a.parts sourceConjugation f).hom =
      (unitaryStructure.hermitian.germ (B.piece i)).hom ≫ (sourceConjugation).germBar.map
        ((a.part i).incomingMap ≫ a.parts.leg i)
    rw [Category.assoc,Pieces.leg_barIso,← Category.assoc]
    erw [hg i,Category.assoc,← (sourceConjugation).germBar.map_comp]
    rfl

end UnitaryStructure.Translations
end Wormholes.Source.SmoothStack
