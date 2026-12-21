module

public import Wormholes.SourceRegionWithBoundary

/-!
# Joint continuity of gluing with fixed boundary identifications

In this auxiliary criterion one gives a topology on 𝓧-isomorphism classes
of compact regions with identified boundary S and assumes joint continuity
on compatible pairs. The target has the final topology on closed
𝓧-manifolds (§4.1). Thus continuity as a function of β > 0 follows by
varying a short piece and keeping the complement fixed.

The proof of `Wormholes.Source.theorem_1_1` instead uses continuity of
descent on a fixed finite diagram and proves continuity of gluing
to a fixed complement in `RegionFamily.continuous_of_descent`.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {S : sources.GermRep}


open GeometricAmplitude RegionWithBoundaryMap

structure GluingTopology (structureTopology : sources.XStructureTopology) where
  onRegions : ∀ S : sources.GermRep, TopologicalSpace (RegionWithBoundaryMap.Class S)
  continuous :
    letI := onRegions
    letI := structureTopology.onStructures
    letI := finalTopology sources.classOf
    ∀ S : sources.GermRep, IsCompact S.carrier → Continuous (RegionWithBoundaryMap.glue (S := S))

namespace GluingTopology

variable {structureTopology : sources.XStructureTopology} (L : GluingTopology structureTopology)

theorem glue_family {I : Type*} [TopologicalSpace I] (hS : IsCompact S.carrier)
    (x y : I → RegionWithBoundaryMap.Class S) (f : I → sources.ClosedIsoClass) :
    letI := L.onRegions
    letI := structureTopology.onStructures
    letI := finalTopology sources.classOf
    Continuous x → Continuous y → (∀ i, (x i).Glues (y i) (f i)) → Continuous f := by
  let _ := L.onRegions
  let _ := structureTopology.onStructures
  let _ := finalTopology sources.classOf
  intro hx hy h
  let p : I → Compatible S := fun i => ⟨(x i,y i),f i,h i⟩
  have hp : Continuous p := (hx.prodMk hy).subtype_mk _
  have he : RegionWithBoundaryMap.glue ∘ p = f := funext fun i => glue_eq (p i) (h i)
  rw [← he]
  exact (L.continuous S hS).comp hp

def Short (x : Ioi (0 : ℝ) → RegionWithBoundaryMap.Class S) : Prop :=
  letI := L.onRegions
  ∃ ε : ℝ, 0 < ε ∧ Continuous (fun t : Ioo 0 ε => x ⟨t,t.property.1⟩)

theorem glue_short (hS : IsCompact S.carrier)
    {x : Ioi (0 : ℝ) → RegionWithBoundaryMap.Class S}
    (hx : L.Short x) (y : Ioi (0 : ℝ) → RegionWithBoundaryMap.Class S) (f : ℝ → sources.ClosedIsoClass)
    (h : ∀ s t, (x s).Glues (y t) (f (s.val + t.val))) :
    letI := structureTopology.onStructures
    letI := finalTopology sources.classOf
    ContinuousOn f (Ioi 0) := by
  let _ := L.onRegions
  let _ := structureTopology.onStructures
  let _ := finalTopology sources.classOf
  obtain ⟨ε,hε,hx⟩ := hx
  intro r hr
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hε (show 0 < r from hr))
  let b : Ioi (0 : ℝ) := ⟨r - a,sub_pos.mpr (lt_min_iff.mp ha').2⟩
  have hr' : r ∈ Ioo b.val (ε + b.val) := by
    exact ⟨sub_lt_self r ha,by
      rw [← sub_lt_iff_lt_add,show r - b.val = a from sub_sub_cancel _ _]
      exact (lt_min_iff.mp ha').1⟩
  let V := Ioo b.val (ε + b.val)
  let p : V → Ioo 0 ε := fun t =>
    ⟨t.val - b.val,sub_pos.mpr t.property.1,sub_lt_iff_lt_add.mpr t.property.2⟩
  have hp : Continuous p := (continuous_subtype_val.sub continuous_const).subtype_mk _
  have hc : Continuous (V.domRestrict f) := by
    apply L.glue_family hS _ (fun _ => y b) _ (hx.comp hp) continuous_const
    intro t
    have eq : t.val - b.val + b.val = t.val := sub_add_cancel _ _
    simpa only [Function.comp_apply, p, eq, domRestrict_apply] using h ⟨p t,(p t).property.1⟩ b
  have hw := (continuousWithinAt_iff_continuousAt_domRestrict f hr').mpr (hc.continuousAt)
  exact (hw.continuousAt (isOpen_Ioo.mem_nhds hr')).continuousWithinAt

end GluingTopology

end Wormholes.Source.SmoothStack.GermRep
