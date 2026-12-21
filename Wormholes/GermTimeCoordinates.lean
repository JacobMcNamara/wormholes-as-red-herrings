module

public import Wormholes.GermAmbientStructure
public import Wormholes.GermEtaleShift

/-!
# Product coordinates on an ambient cylinder

The ambient family may also include arbitrary manifolds with other
topologies. It suffices to have product coordinates on the chosen
member. For the local diffeomorphism rule smooth product coordinates
give all admissible translations.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

open CategoryTheory Set Cylinder SectionGerm
open scoped Manifold ContDiff

universe v u w b
variable {D : Type v} {Y : D → Type u} [∀ i, TopologicalSpace (Y i)]
  {admissibility : Rule Y} {sheaves : StructureSheaves.{v,u,w} Y} {pullbacks : Pullbacks admissibility sheaves}
    {i : D}
  {B : Type b} [TopologicalSpace B]

/-- Coordinates identifying the ambient space with ℝ × B in which each time
translation satisfies the chosen condition `admissibility.adm` on maps. For a
diffeomorphism onto ℝ × B this follows from smoothness of the translations
and their inverses (`ofDiffeomorph`). -/
structure TimeCoordinates (admissibility : Rule Y) (i : D) (B : Type b) [TopologicalSpace B] where
  chart : Y i ≃ₜ ℝ × B
  admissible : ∀ a : ℝ, ∀ x,
    admissibility.adm (fun y => chart.symm (timeTranslation B a (chart y))) x

namespace TimeCoordinates
variable (C : TimeCoordinates admissibility i B)

def translation (a : ℝ) (x : Y i) : Y i := C.chart.symm (timeTranslation B a (C.chart x))

theorem translation_adm (a : ℝ) (x : Y i) : admissibility.adm (C.translation a) x := C.admissible a x

@[simp] theorem chart_translation (a : ℝ) (x : Y i) :
    C.chart (C.translation a x) = timeTranslation B a (C.chart x) :=
  C.chart.apply_symm_apply _

theorem continuous_translation (a : ℝ) : Continuous (C.translation a) :=
  continuous_iff_continuousAt.mpr fun x => admissibility.continuous (C.translation_adm a x)

@[simp] theorem translation_zero (x : Y i) : C.translation 0 x = x := by
  apply C.chart.injective
  rw [chart_translation]
  simp [timeTranslation]

theorem translation_translation (a b : ℝ) (x : Y i) : C.translation a (C.translation b x) =
    C.translation (a+b) x := by
  apply C.chart.injective
  rw [chart_translation, chart_translation, chart_translation]
  simp [timeTranslation, add_assoc]

theorem translation_image {s t : Set (ℝ × B)} {a : ℝ} (e : timeTranslation B a '' s = t) :
    C.translation a '' (C.chart ⁻¹' s) = (C.chart ⁻¹' t) := by
  rw [← e]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨C.chart y,hy,(C.chart_translation a y).symm⟩
  · rintro ⟨y,hy,h⟩
    refine ⟨C.chart.symm y,show C.chart (C.chart.symm y) ∈ s by simpa,?_⟩
    apply C.chart.injective
    rwa [chart_translation, Homeomorph.apply_symm_apply]

variable {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace]
  (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) [ChartedSpace ModelSpace B]
    [∀ i, ChartedSpace (ModelProd ℝ ModelSpace) (Y i)]

local notation "productModel" => ModelWithCorners.prod (𝓘(ℝ, ℝ)) smoothModel

def ofDiffeomorph (e : Diffeomorph productModel productModel (Y i) (ℝ × B) ∞) :
    TimeCoordinates (Rule.etale productModel Y) i B where
  chart := e.toHomeomorph
  admissible a x :=
    ((e.trans (timeTranslationDiffeomorph smoothModel B a)).trans e.symm).isLocalDiffeomorph x

end TimeCoordinates

end Wormholes.Spatial.Germ
