module

public import Wormholes.SourcePositiveTime

/-!
# The disjoint union and conjugation laws for C_B(t)

Both laws hold in a common short interval. Repeated doubling gives
them for every positive t. Together with the semigroup, reflection
and factorization results of SourcePositiveTime this constructs the
cylinders used in reconstruction. No identity bordism at t = 0 is
adjoined. The topology of the thermal trace is treated in SourceThermal.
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

local notation "bordismCategory" => unitaryStructure.category


variable [LocallyCompactSpace ModelSpace]
local notation "𝒞" => unitaryStructure.category.bordisms


theorem union (B D : unitaryStructure.Boundaries) (t : ℝ) (ht : 0 < t) :
    translations.atTime (B.sum D) t ht = (𝒞).pair (translations.atTime B t ht) (translations.atTime D t ht) := by
  let P (s : ℝ) := ∀ h : 0 < s,
    translations.atTime (B.sum D) s h = (𝒞).pair (translations.atTime B s h) (translations.atTime D s h)
  refine induction_half P ?_ ?_ t ht ht
  · filter_upwards [translations.small B,translations.small D,translations.small (B.sum D)] with s h k m
    intro hs
    erw [translations.atTime_short hs m,translations.atTime_short hs h,translations.atTime_short hs k]
    exact short_pair h k m
  · intro s hs ih h
    erw [translations.halves (B.sum D) h,translations.halves B h,translations.halves D h,(𝒞).interchange,ih
      (half_pos hs)]
    rfl

theorem conjugate (B : unitaryStructure.Boundaries) (t : ℝ) (ht : 0 < t) :
    Outward.bar unitaryStructure.data (bordismCategory).hermitianLaws (bordismCategory).regionConjugation
      (translations.atTime B t ht) =
      translations.atTime (unitaryStructure.conjugate B) t ht := by
  let P (s : ℝ) := ∀ h : 0 < s, Outward.bar unitaryStructure.data (bordismCategory).hermitianLaws
    (bordismCategory).regionConjugation (translations.atTime B s h) =
    translations.atTime (unitaryStructure.conjugate B) s h
  refine induction_half P ?_ ?_ t ht ht
  · filter_upwards [translations.small B,translations.small (unitaryStructure.conjugate B),translations.stable
      B] with s h k he
    intro hs
    erw [translations.atTime_short hs h,translations.atTime_short hs k]
    exact he h k
  · intro s hs ih h
    erw [translations.halves B h,translations.halves (unitaryStructure.conjugate B) h,
      (bordismCategory).covariant (translations.atTime B _ (half_pos h)) (translations.atTime B _
        (half_pos h)),ih (half_pos hs)]
    rfl

/-- The cylinder structure is constructed entirely from the geometric input. -/
def cylinders : (bordismCategory).Cylinders where
  atTime := translations.atTime
  append := translations.append
  reflect := translations.reflect
  union := translations.union
  cut := translations.factor
  stable := translations.conjugate

theorem cylinders_pos (B : unitaryStructure.Boundaries) (ht : 0 < t) :
    translations.cylinders.toCylinders.cyl B t = translations.atTime B t ht :=
  translations.cylinders.toCylinders.cyl_pos B t ht

end UnitaryStructure.Translations
end Wormholes.Source.SmoothStack
