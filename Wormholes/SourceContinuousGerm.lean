module

public import Wormholes.SourceGermTopology
public import Wormholes.SourceShortCylinderRegion

/-!
# Continuity of the chosen time translations near zero

Fix the initial slice at time zero and the ambient 𝓧-manifold N
of its time chart. For t near zero take the germ along that slice
of the 𝓧-preserving translation into N. Its image, the slice at time
t, and the identification of 𝓧-structures there may vary.

`ContinuousGerm` asks for continuity as a function of t on a
neighborhood of zero. This is the compatibility with the chosen
topology used for the local symmetry of §3.2.1. A continuous family
on one common neighborhood of the slice suffices. It is not required
as part of the test.

We deduce continuity of the two boundary identifications of short
cylinders. Continuity after closing up the cylinder additionally
uses `ContinuousDescent`. No continuity condition on ζ enters here.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial
open GermRep TopologicalSpace Set

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
namespace LocalTimeTranslations

variable {SpatialFactor : Type u} [TopologicalSpace SpatialFactor] {N : sources.XManifold} {timeCoordinate :
  N.base.TimeCoordinate SpatialFactor}
  (translations : LocalTimeTranslations (sources := sources) N timeCoordinate)
variable {K L R : Set N.base.space} {s t : ℝ}


open Filter XLocalDiffeomorphTopology
open scoped Topology

/-- Continuity on some two-sided neighborhood V of t = 0, with
values in `GermInto translations.zeroSlice N`. Only the domain of the germ and
the ambient target are fixed. -/
def ContinuousGerm (mapTopology : sources.XLocalDiffeomorphTopology) : Prop :=
  ∃ (V : Set ℝ) (_ : V ∈ 𝓝 0) (h : ∀ s : V, CanTranslate N timeCoordinate s.val translations.zeroSlice.carrier
    univ),
    Continuous[inferInstance,mapTopology.onGerms translations.zeroSlice N] (fun s => translations.translateGerm
      (h s))

variable {mapTopology : sources.XLocalDiffeomorphTopology} {translations}

theorem continuousGerm_of_localDiffeomorphisms {V : Set ℝ} (hv : V ∈ 𝓝 0)
    (U : DomainNeighborhood translations.zeroSlice) (f : V → (part N U.val ⟶ N))
    (hf : Continuous[inferInstance,mapTopology.hom _ _] f)
    (hr : ∀ s, translations.Translates s.val (enter N U.val) (f s)) :
    translations.ContinuousGerm mapTopology := by
  have h (s : V) : CanTranslate N timeCoordinate s.val translations.zeroSlice.carrier univ := by
    intro x hx
    obtain ⟨a,ha,he⟩ := hr s
    refine ⟨_,mem_univ _,(translations.coord s.val (a.base ⟨x,U.property hx⟩)).trans ?_⟩
    have e := congrArg (fun m : part N U.val ⟶ N => m.base ⟨x,U.property hx⟩) ha
    exact congrArg (timeCoordinate.translate s.val) e
  refine ⟨V,hv,h,?_⟩
  have eq : (fun s => translations.translateGerm (h s)) = toGerm translations.zeroSlice N U ∘ f := by
    funext s
    let p : Chart N translations.zeroSlice.carrier (onSet N univ) :=
      ⟨U.val,U.property,f s,fun _ _ => mem_univ _⟩
    let _ := shrink_iso _ (translations.zeroSlice.incl_shrink U.val U.property)
    apply (cancel_epi ((germs sources).map (translations.zeroSlice.incl U.val))).mp
    exact (translations.map_translateGerm _ p.leg (h s) (hr s)).trans p.incl_germ.symm
  rw [eq]
  let _ := mapTopology.hom
  let _ := mapTopology.onGerms translations.zeroSlice N
  exact (mapTopology.continuous_toGerm _ _ U).comp hf

variable [Nonempty N.base.space] [T2Space SpatialFactor] [SecondCountableTopology SpatialFactor]

omit [Nonempty N.base.space] [T2Space SpatialFactor] [SecondCountableTopology SpatialFactor] in
/-- The initial boundary identification is constant in N. -/
theorem continuous_start {I : Set ℝ} (h : ∀ s : I, translations.Short s.val) (mapTopology :
    sources.XLocalDiffeomorphTopology) :
    Continuous[inferInstance,mapTopology.onGerms translations.zeroSlice N]
      (fun s => start (h s) ≫ sub N (subset_univ _)) := by
  let _ := mapTopology.onGerms translations.zeroSlice N
  simp only [start,sub_comp]
  exact (continuous_const (X := I) (y := (sub N (subset_univ translations.zeroSlice.carrier) :
    GermInto translations.zeroSlice N)))

/-- The final boundary identification into N varies continuously
for sufficiently small positive cylinder parameters. -/
theorem ContinuousGerm.ends (e : translations.ContinuousGerm mapTopology) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : ∀ s : Ioo (0 : ℝ) t, translations.Short s.val,
      Continuous[inferInstance,mapTopology.onGerms translations.zeroSlice N]
        (fun s => finish (h s) ≫ sub N (subset_univ _)) := by
  obtain ⟨V,hv,k,hk⟩ := e
  obtain ⟨u,hu,huv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds hv : V ∈ 𝓝[>] 0)
  filter_upwards [Ioo_mem_nhdsGT hu] with t ht
  intro h
  let j : Ioo (0 : ℝ) t → V :=
    fun s => ⟨s.val,huv ⟨s.property.1,s.property.2.trans ht.2⟩⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have he : (fun s => finish (h s) ≫ sub N (subset_univ _)) =
      (fun r => translations.translateGerm (k r)) ∘ j :=
    funext fun s => translations.translateGerm_sub (h s).to_end (subset_univ _) (k (j s))
  rw [he]
  let _ := mapTopology.onGerms translations.zeroSlice N
  exact hk.comp hj

end LocalTimeTranslations
end Wormholes.Source.SmoothStack
