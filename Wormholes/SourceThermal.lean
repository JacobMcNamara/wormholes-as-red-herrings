module

public import Wormholes.SourceThermalOverlap
public import Wormholes.SourceCylinderFixedCover

/-!
# Continuity of β ↦ S¹_β × B for β > 0 (B.26)

Given β > 0, write β = a+b with a short and b positive. Vary a in
an open interval, keeping b and the complementary bordism fixed.
The class of the ordinary trace (3.28) is obtained by gluing the
short cylinder to that complement. Both maps on its boundary vary
continuously. The domain points [0,1] × Bᵢ and the incidence maps of
the cover are fixed.

`continuous_thermalClass` uses continuity of descent and of the
chosen translations. This is where the compatibility with gluing
implicit in the proof of Proposition B.4 enters the thermal argument.
`thermal` transfers the result to the space of closed 𝓧-manifolds
up to 𝓧-isomorphism. Axiom 4.4
then gives continuity of the scalar partition function. Neither the
class nor its continuity is supplied as QFT data.

The lemma `continuous_thermalClass_of_gluing` gives an alternative
sufficient criterion. Theorem 1.1 uses `continuous_thermalClass`.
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


variable [LocallyCompactSpace ModelSpace]


open Set

/-- Continuity with respect to a for short a > 0 and each fixed
b > 0 gives continuity with respect to β = a+b on all of (0,∞). -/
theorem continuousOn_of_short_add {Y : Type*} [TopologicalSpace Y]
    {f : ℝ → Y} {ε : ℝ} (he : 0 < ε)
    (h : ∀ b, 0 < b → Continuous (fun a : Ioo (0 : ℝ) ε => f (a.val + b))) :
    ContinuousOn f (Ioi 0) := by
  intro r hr
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min he (show 0 < r from hr))
  let b := r - a
  have hb : 0 < b := sub_pos.mpr (lt_min_iff.mp ha').2
  have hv : r ∈ Ioo b (ε + b) := by
    exact ⟨sub_lt_self r ha,by
      rw [← sub_lt_iff_lt_add,show r - b = a from sub_sub_cancel _ _]
      exact (lt_min_iff.mp ha').1⟩
  let V := Ioo b (ε + b)
  let p : V → Ioo 0 ε := fun t =>
    ⟨t.val - b,sub_pos.mpr t.property.1,sub_lt_iff_lt_add.mpr t.property.2⟩
  have hp : Continuous p := (continuous_subtype_val.sub continuous_const).subtype_mk _
  have hc : Continuous (V.domRestrict f) := by
    change Continuous (fun x : V => f x.val)
    simpa only [Function.comp_def,p,sub_add_cancel] using (h b hb).comp hp
  have hw := (continuousWithinAt_iff_continuousAt_domRestrict f hv).mpr hc.continuousAt
  exact (hw.continuousAt (isOpen_Ioo.mem_nhds hv)).continuousWithinAt

variable {translations} {mapTopology : sources.XLocalDiffeomorphTopology} {structureTopology :
  sources.XStructureTopology}

/-- The alternative argument if continuity of gluing with specified boundary identifications is known. -/
theorem continuous_thermalClass_of_gluing (glue : structureTopology.ContinuityWithFixedComplement.{u,v,h,v',u',w} mapTopology boundaryModel)
    (hc : translations.ContinuousTranslations mapTopology) (B : unitaryStructure.Boundaries) :
    letI := structureTopology.classes
    ContinuousOn (translations.thermalClass B) (Ioi 0) := by
  let _ := structureTopology.classes
  obtain ⟨ε,hε,h⟩ := hc.shortCylinderFamily B
  let q := family (boundaryComponents unitaryStructure.forgetHermitian (ends unitaryStructure B))
  apply continuousOn_of_short_add hε
  intro b hb
  obtain ⟨y,hr,hy⟩ := h.glues q hb
  exact glue (D := fun i => unitaryStructure.forgetHermitian.obj ((ends unitaryStructure B).piece i)) q
    h.regionFamily (h.parametrizesBoundary q)
    (fun s => (h.filling s).outward.regular) y hr _ hy

/-- The ordinary thermal trace varies continuously as a class of
closed 𝓧-manifolds. The conclusion is entirely geometric. -/
theorem continuous_thermalClass (descent : structureTopology.ContinuousDescent.{u,v,h,v',u',w} mapTopology)
    (hc : translations.ContinuousTranslations mapTopology) (B : unitaryStructure.Boundaries) :
    letI := structureTopology.classes
    ContinuousOn (translations.thermalClass B) (Ioi 0) := by
  let _ := structureTopology.classes
  obtain ⟨ε,hε,h⟩ := hc.shortCylinderFamily B
  let q := family (boundaryComponents unitaryStructure.forgetHermitian (ends unitaryStructure B))
  apply continuousOn_of_short_add hε
  intro b hb
  obtain ⟨y,_,hy⟩ := h.glues q hb
  exact RegionFamily.continuous_of_descent h.fixedParameters descent _ hy

/-- Transfer along the homeomorphism between closed 𝓧-isomorphism
classes and endomorphisms of the empty boundary. -/
theorem thermal (descent : structureTopology.ContinuousDescent.{u,v,h,v',u',w} mapTopology)
    (hc : translations.ContinuousTranslations mapTopology) :
    letI := unitaryStructure.closedTopology structureTopology
    translations.cylinders.Thermal := by
  let _ := structureTopology.classes
  let _ := unitaryStructure.closedTopology structureTopology
  intro B
  have h := (unitaryStructure.closedHomeomorph structureTopology).symm.continuous.comp_continuousOn
    (continuous_thermalClass descent hc B)
  exact h.congr fun t _ => ((unitaryStructure.closedHomeomorph structureTopology).symm_apply_apply _).symm

end UnitaryStructure.Translations
end Wormholes.Source.SmoothStack
