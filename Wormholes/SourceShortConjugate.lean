module

public import Wormholes.SourceTranslationData

/-!
# Conjugation of a simultaneous short cylinder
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
local notation "barFunctor" => unitaryStructure.hermitian.bar
local notation "reversesArrow" => unitaryStructure.reverses


theorem compatible (B : unitaryStructure.Boundaries) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (h : translations.Short B t) (k : translations.Short (unitaryStructure.conjugate
      B) t),
      ∀ i : B.Index, ((shortCylinders k).part i).Conjugates ((shortCylinders h).part i) sourceConjugation
        (Iso.refl _) := by
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : B.Index,
      ∀ (k : (translations.localAction ((barFunctor).obj (B.piece i))).action.Short t)
        (h : (translations.localAction (B.piece i)).action.Short t),
      (Slice.TranslationCollar.shortCylinder k).Conjugates (Slice.TranslationCollar.shortCylinder h)
        sourceConjugation (Iso.refl _) :=
    eventually_all.mpr fun i => Slice.TranslationCollar.conjugates (translations.bar (B.piece i))
  exact he.mono fun _ ht h k i => ht i (k i) (h i)

theorem stable [LocallyCompactSpace ModelSpace] (B : unitaryStructure.Boundaries) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (h : translations.Short B t) (k : translations.Short (unitaryStructure.conjugate
      B) t),
      Outward.bar unitaryStructure.data (bordismCategory).hermitianLaws (bordismCategory).regionConjugation
        (shortArrow h) = shortArrow k := by
  filter_upwards [translations.compatible B] with t ht
  intro h k
  let a := shortCylinders h
  let b := shortCylinders k
  choose f hf hg using ht h k
  have hr := rep_bar unitaryStructure.forgetHermitian sourceConjugation unitaryStructure.data
    unitaryStructure.hermitian.bar_inclusion unitaryStructure.hermitian.reverseArrowOfTime_inclusion
    (bordismCategory).hermitianLaws (a.rep (reversesArrow))
  symm
  apply (b.rep (reversesArrow)).iso hr (b.parts.barIso a.parts sourceConjugation f)
  · funext i
    change ((b.part i).incomingMap ≫ b.parts.leg i) ≫ (b.parts.barIso a.parts sourceConjugation f).hom =
      𝟙 _ ≫ (sourceConjugation).germBar.map ((a.part i).incomingMap ≫ a.parts.leg i)
    erw [Category.assoc,Pieces.leg_barIso,← Category.assoc,hf i,Category.assoc,
      ← (sourceConjugation).germBar.map_comp]
    rfl
  · funext i
    change ((b.part i).outgoingMap ≫ b.parts.leg i) ≫ (b.parts.barIso a.parts sourceConjugation f).hom =
      𝟙 _ ≫ (sourceConjugation).germBar.map ((a.part i).outgoingMap ≫ a.parts.leg i)
    erw [Category.assoc,Pieces.leg_barIso,← Category.assoc,hg i,Category.assoc,
      ← (sourceConjugation).germBar.map_comp]
    rfl

end UnitaryStructure.Translations
end Wormholes.Source.SmoothStack
