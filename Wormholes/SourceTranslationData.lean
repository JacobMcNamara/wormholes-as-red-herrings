module

public import Wormholes.SourceSliceAction
public import Wormholes.SourceUnitaryStructure
public import Wormholes.SourceComponentCylinderUnion
public import Wormholes.SourceComponentCylinderComposition
public import Wormholes.SourceCylinderCutAtOneComponent

/-!
# From the local symmetry at each component to a short cylinder

Use the Hermitian structure ρ_B to test reversal of t and conjugation
to test preservation of t, as in SourceSliceAction. For a finite
disjoint union B choose a common interval in which the local charts
all contain the short cylinders [−t,t] × Bᵢ. This uses compactness and finiteness.

`shortArrow` represents C_B(t) by the union of the positive strips
with their two boundary identifications. `short_append` proves (3.22)
when s, t and s+t are all short.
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

namespace UnitaryStructure

variable (unitaryStructure : UnitaryStructure.{u,v,h,v',u',w} sources boundaryModel)

abbrev Translations := Slice.TranslationsFor unitaryStructure.forgetHermitian unitaryStructure.conjugation
    unitaryStructure.hermitian.bar
  unitaryStructure.hermitian.germ (fun _ => Iso.refl _)

abbrev conjugate (B : unitaryStructure.Boundaries) : unitaryStructure.Boundaries :=
    (Boundary.map unitaryStructure.hermitian.bar).obj B

namespace Translations
variable {unitaryStructure} (translations : unitaryStructure.Translations) {s t : ℝ}
open Filter
open scoped Topology

def Short (B : unitaryStructure.Boundaries) (t : ℝ) : Prop :=
  ∀ i : B.Index, (translations.localAction (B.piece i)).action.Short t

theorem small (B : unitaryStructure.Boundaries) : ∀ᶠ t in 𝓝[>] (0 : ℝ), translations.Short B t :=
  Filter.eventually_all.mpr fun i => (translations.localAction (B.piece i)).small

variable {translations} {B D : unitaryStructure.Boundaries}

theorem Short.mono (h : translations.Short B t) (hs : 0 < s) (hst : s ≤ t) : translations.Short B s :=
  fun i => (h i).mono hs hst

def shortCylinders (h : translations.Short B t) : ComponentSelfBordisms unitaryStructure.forgetHermitian B where
  part i := Slice.TranslationCollar.shortCylinder (h i)

def shortArrow (h : translations.Short B t) : unitaryStructure.Bordism B B :=
    (shortCylinders h).arrow unitaryStructure.reverses

theorem short_pair (h : translations.Short B t) (k : translations.Short D t) (m : translations.Short
    (B.sum D) t) :
    shortArrow m = (Bordism.union unitaryStructure.forgetHermitian).tensor unitaryStructure.data (shortArrow h)
      (shortArrow k) := by
  have e : shortCylinders m = (shortCylinders h).pair (shortCylinders k) := by
    unfold shortCylinders ComponentSelfBordisms.pair
    congr 1
    funext i
    rcases i with i | i <;> rfl
  rw [shortArrow,e,ComponentSelfBordisms.arrow_pair]
  rfl

theorem short_append [LocallyCompactSpace ModelSpace] (h : translations.Short B s) (k : translations.Short B t)
    (m : translations.Short B (s+t)) :
    shortArrow m = (gluingAction unitaryStructure.reverses).compose (shortArrow h) (shortArrow k) := by
  have n : translations.Short B (t+s) := add_comm s t ▸ m
  have a := (shortCylinders k).append (shortCylinders h) (shortCylinders n) unitaryStructure.reverses
    (fun i => Slice.TranslationCollar.appends (k i) (h i) (n i))
  have eq : ∀ u (h' : translations.Short B u), u = s+t → shortArrow h' = shortArrow m := by
    rintro _ _ rfl
    rfl
  exact (eq _ n (add_comm t s)).symm.trans a.symm

end Translations
end UnitaryStructure
end Wormholes.Source.SmoothStack
