module

public import Wormholes.SourceShortCylinderFamily
public import Wormholes.SourceCylinders
public import Wormholes.SourceZeta

/-!
# S¹_β × B and the ordinary trace (B.26)

For t > 0 let `thermalClass B t` be the 𝓧-isomorphism class obtained
by closing C_B(t) with the twist θ_B, (3.28). Identifying the ends
directly would give the super-trace (3.27).

`overlap` identifies the ordinary trace at s+t with the pairing of
the kets of C_B(t) and C_B(s), using (3.31) and the gluing identity
(A.16). For t fixed, reflect the first ket. It gives one fixed
complement for all short s. The comparison which supplies the twist
is on this complementary side. The maps of the varying strip are
the inclusion and translation by s.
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


variable [LocallyCompactSpace ModelSpace]
local notation "𝒞" => unitaryStructure.category.bordisms


open Set

/-- The closed 𝓧-manifold of the ordinary trace, up to 𝓧-isomorphism.
The intended cylinder parameter t is positive. No ζ is evaluated. -/
def thermalClass (B : unitaryStructure.Boundaries) (t : ℝ) : sources.ClosedIsoClass :=
  unitaryStructure.closed ((𝒞).bordismTrace (translations.cylinders.toCylinders.cyl B t))

theorem overlap (B : unitaryStructure.Boundaries) (hs : 0 < s) (ht : 0 < t) :
    translations.thermalClass B (s+t) = unitaryStructure.closed ((𝒞).reflection.overlap (B :=
      ends unitaryStructure B)
      (ketBordism unitaryStructure.data B B (translations.atTime B t ht)) (ketBordism unitaryStructure.data B B
        (translations.atTime B s hs))) := by
  unfold thermalClass
  apply congrArg unitaryStructure.closed
  erw [add_comm s t,translations.cylinders_pos B (add_pos ht hs),translations.append B t s ht hs]
  refine Eq.trans ?_ ((bordismCategory).ketBordism_pairing (translations.atTime B t ht)
    (translations.atTime B s hs)).symm
  rw [translations.reflect]

variable {translations} {mapTopology : sources.XLocalDiffeomorphTopology}

theorem reflected_boundaryIdentifications {C : unitaryStructure.Boundaries}
    {x : Filling unitaryStructure.forgetHermitian C}
    {f : unitaryStructure.Bordism unitaryStructure.empty C}
      (hx : x.Represents unitaryStructure.forgetArrowOfTime f) :
    BoundaryIdentifications (x.reflected sourceConjugation unitaryStructure.reflection)
      (blank unitaryStructure.forgetHermitian ((sourceConjugation).barGermRep.obj x.region)) := by
  have hd := rep_dagger unitaryStructure.forgetHermitian sourceConjugation unitaryStructure.data
    unitaryStructure.hermitian.bar_inclusion unitaryStructure.hermitian.reverseArrowOfTime_inclusion
    (bordismCategory).hermitianLaws (a := blank unitaryStructure.forgetHermitian x.region)
      (b := x.boundaryMaps) hx
  rw [unitaryStructure.reflection_eq] at hd
  have e := boundaryIdentifications_of_represents (reversesArrow) hd
  rw [blank_eq (reflectEdges sourceConjugation unitaryStructure.reflection
    (blank unitaryStructure.forgetHermitian x.region))] at e
  exact e

/-- There is one fixed complement y for every parameter s in the
short interval. Gluing to y gives the class at s+t. -/
theorem ShortCylinderFamily.glues {ε : ℝ} (h : translations.ShortCylinderFamily mapTopology B ε)
    (boundaryUnion : BoundaryUnion (boundaryComponents unitaryStructure.forgetHermitian (ends unitaryStructure
      B))) (ht : 0 < t) :
    ∃ y : RegionWithBoundaryMap boundaryUnion.apex.germRep, BoundaryModel smoothModel boundaryModel
      y.region.carrier ∧
      ∀ s : Ioo (0 : ℝ) ε,
      GluedClass (h.regionFamily.boundaryMap boundaryUnion s) y.boundaryMap (translations.thermalClass B
        (s.val+t)) := by
  obtain ⟨x,hx⟩ := Filling.exists_rep (reversesArrow) (ketBordism unitaryStructure.data B B
    (translations.atTime B t ht))
  refine ⟨x.dualRegion sourceConjugation unitaryStructure.reflection boundaryUnion
    (reflected_boundaryIdentifications hx),
    (reflected_boundaryIdentifications hx).regular,fun s => ?_⟩
  have he := translations.overlap B s.property.1 ht
  erw [translations.atTime_short s.property.1 (h.short s)] at he
  exact (unitaryStructure.pairing boundaryUnion hx (h.represents s) _).mpr he

end UnitaryStructure.Translations
end Wormholes.Source.SmoothStack
