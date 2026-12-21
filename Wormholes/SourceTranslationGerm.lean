module

public import Wormholes.SourceBoundaryGermLimit
public import Wormholes.SourceGermImage
public import Mathlib.Order.Filter.Germ.Basic

/-!
# What data determine a short cylinder?

Two kinds of germ occur. For each sufficiently small displacement t,
`translatedSlice t` is the germ along the spatial manifold B of an
𝓧-preserving local diffeomorphism into its original ambient spacetime.
The image of B varies with t. The germ of this *function of t* at zero
is `translationGerm`. It can be compared for two choices of time chart.

The images for displacements between 0 and t sweep out the short
cylinder. Equality of the time germs gives an 𝓧-isomorphism respecting
both boundary identifications (`compare_shortCylinder`). SourceCylinderGerm
extends this independence of representatives to every positive t.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Slice.TranslationCollar

open CategoryTheory Wormholes.Spatial.Germ Set Filter
open LocalTimeTranslations XLocalDiffeomorphTopology
open scoped Topology

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {boundaryModel : Set ModelSpace}
    {X : Slice sources boundaryModel}
variable (d : X.TranslationCollar) {s t : ℝ}

local notation "germOf" => Functor.obj (germs sources)
local notation "N" => X.germRep.ambient

/-- View a piece of the patch in the original ambient manifold. -/
def ambientLeg (V : Set d.source.base.space) :
    onSet d.source V ⟶ onSet N univ :=
  ⟨enter N d.domain,fun _ _ => mem_univ _⟩

abbrev inAmbient (t : ℝ) : GermInto (d.action.cylinderRegion t) X.germRep.ambient :=
  (germs sources).map (d.ambientLeg (d.action.cylinderRegion t).carrier)

theorem inAmbient_point (x : (d.action.cylinderRegion t).carrier) :
    (point (d.inAmbient t) x).val = x.val.val :=
  point_map_val _ _

theorem inAmbient_injective (t : ℝ) : Function.Injective (point (d.inAmbient t)) := by
  intro x y e
  exact Subtype.ext (Subtype.ext ((d.inAmbient_point x).symm.trans
    ((congrArg Subtype.val e).trans (d.inAmbient_point y))))

theorem inAmbient_mono (t : ℝ) : Mono (d.inAmbient t) := by
  let _ := mono_of_injective (d.ambientLeg (d.action.cylinderRegion t).carrier)
    (fun _ _ e => Subtype.ext e)
  exact map_mono _

/-- Translate B inside the chosen neighborhood, then include into
the original ambient 𝓧-manifold. Outside the domain of the translation
we use the inclusion, which does not affect the germ at zero. -/
def translatedSlice (t : ℝ) : GermInto X.germRep X.germRep.ambient := by
  classical
  exact if h : CanTranslate d.source d.patch t d.action.zeroSlice.carrier univ then
    d.identifyZeroSlice.hom ≫ d.action.translateGerm h ≫ (germs sources).map (d.ambientLeg univ)
  else sub X.germRep.ambient (subset_univ X.germRep.carrier)

def translationGerm : Filter.Germ (𝓝 (0 : ℝ)) (GermInto X.germRep X.germRep.ambient) :=
  d.translatedSlice

theorem translatedSlice_eq (h : CanTranslate d.source d.patch t d.action.zeroSlice.carrier univ) :
    d.translatedSlice t = d.identifyZeroSlice.hom ≫ d.action.translateGerm h ≫
      (germs sources).map (d.ambientLeg univ) := by
  unfold translatedSlice
  exact dite_eq_left h

theorem leg_sub {U V : Set d.source.base.space} (h : U ⊆ V) :
    sub d.source h ≫ (germs sources).map (d.ambientLeg V) = (germs sources).map (d.ambientLeg U) := by
  rw [sub,← Functor.map_comp]
  exact congrArg (germs sources).map (hom_ext (Category.id_comp _))

theorem translatedSlice_zero :
    d.translatedSlice 0 = sub X.germRep.ambient (subset_univ X.germRep.carrier) := by
  erw [d.translatedSlice_eq (CanTranslate.zero (subset_univ _)),d.action.translateGerm_zero (subset_univ
    d.action.zeroSlice.carrier),d.leg_sub]
  apply (cancel_epi d.identifyZeroSlice.inv).mp
  erw [Iso.inv_hom_id_assoc]
  change _ = (germs sources).map d.inclusion ≫ (germs sources).map (enlarge _ _)
  rw [← Functor.map_comp]
  exact congrArg (germs sources).map (hom_ext (Category.comp_id _).symm)

theorem incomingMap_inAmbient (h : d.action.Short t) :
    (shortCylinder h).incomingMap ≫ d.inAmbient t = d.translatedSlice 0 := by
  erw [d.translatedSlice_eq (CanTranslate.zero (subset_univ _)),d.action.translateGerm_zero (subset_univ
    d.action.zeroSlice.carrier),d.leg_sub]
  change (d.identifyZeroSlice.hom ≫ sub d.source h.zeroSlice_in) ≫ _ = _
  erw [Category.assoc,d.leg_sub]
  rfl

theorem outgoingMap_inAmbient (h : d.action.Short t) :
    (shortCylinder h).outgoingMap ≫ d.inAmbient t = d.translatedSlice t := by
  have p : CanTranslate d.source d.patch t d.action.zeroSlice.carrier univ := by
    intro x hx
    obtain ⟨y,_,he⟩ := h.to_end x hx
    exact ⟨y,mem_univ _,he⟩
  change (d.identifyZeroSlice.hom ≫ d.action.translateGerm h.to_end) ≫ _ = _
  erw [d.translatedSlice_eq p, ← d.action.translateGerm_sub h.to_end (subset_univ _) p,
    Category.assoc d.identifyZeroSlice.hom,Category.assoc (d.action.translateGerm h.to_end)
      (sub d.source (subset_univ _)),d.leg_sub]
  rfl

theorem image_translatedSlice (h : d.action.Short t) :
    spatialImage (d.translatedSlice t) =
      Subtype.val '' {x : d.domain | (d.coord x).1 = t} := by
  rw [← d.outgoingMap_inAmbient h]
  change spatialImage ((d.identifyZeroSlice.hom ≫ finish h) ≫ d.inAmbient t) = _
  erw [Category.assoc,spatialImage_pre_iso d.identifyZeroSlice]
  have eq : spatialImage (finish h ≫ d.inAmbient t) =
      Subtype.val '' (spatialImage (finish h)) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨_,⟨x,rfl⟩,?_⟩
      dsimp only
      erw [point_comp (finish h) (d.inAmbient t),d.inAmbient_point]
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      refine ⟨x,?_⟩
      dsimp only
      erw [point_comp (finish h) (d.inAmbient t),d.inAmbient_point]
  exact eq.trans (congrArg (Set.image Subtype.val) (image_finish h))

theorem swept (h : d.action.Short t) (z : X.germRep.ambient.base.space) :
    z ∈ spatialImage (d.inAmbient t) ↔ z ∈ X.germRep.carrier ∨
      ∃ s ∈ Ioc 0 t, z ∈ spatialImage (d.translatedSlice s) := by
  constructor
  · rintro ⟨x,rfl⟩
    dsimp only
    rw [d.inAmbient_point]
    have hx : (d.coord x.val).1 ∈ Icc 0 t := x.property
    rcases hx.1.eq_or_lt with e|e
    · exact Or.inl ((d.mem_zeroSlice x.val).mp e.symm)
    · right
      refine ⟨_,⟨e,hx.2⟩,?_⟩
      rw [d.image_translatedSlice (h.mono e hx.2)]
      exact ⟨x.val,rfl,rfl⟩
  · rintro (hz|⟨s,hs,hz⟩)
    · let x : d.domain := ⟨z,d.contains hz⟩
      exact ⟨⟨x,h.zeroSlice_in ((d.mem_zeroSlice x).mpr hz)⟩,d.inAmbient_point _⟩
    · rw [d.image_translatedSlice (h.mono hs.1 hs.2)] at hz
      obtain ⟨x,hx,rfl⟩ := hz
      have a : x ∈ (d.action.cylinderRegion t).carrier := by
        change (d.coord x).1 ∈ Icc 0 t
        rw [show (d.coord x).1 = s from hx]
        exact ⟨hs.1.le,hs.2⟩
      exact ⟨⟨x,a⟩,d.inAmbient_point _⟩

variable {d} {a : X.TranslationCollar}

/-- Both boundary identifications are carried by a single 𝓧-isomorphism of the two strips. -/
theorem compare_shortCylinder (e : d.translationGerm = a.translationGerm) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (h : d.action.Short t) (k : a.action.Short t),
      ∃ i : germOf (shortCylinder h).region ≅ germOf (shortCylinder k).region,
        (shortCylinder h).incomingMap ≫ i.hom = (shortCylinder k).incomingMap ∧
        (shortCylinder h).outgoingMap ≫ i.hom = (shortCylinder k).outgoingMap := by
  have same : ∀ᶠ s in 𝓝[>] (0 : ℝ), d.translatedSlice s = a.translatedSlice s :=
    (Filter.Germ.coe_eq.mp e).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,hε,eq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp same
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  intro h k
  have hv (s : ℝ) (hs : s ∈ Ioc 0 t) : d.translatedSlice s = a.translatedSlice s :=
    eq ⟨hs.1,hs.2.trans_lt ht.2⟩
  have he : spatialImage (d.inAmbient t) = spatialImage (a.inAmbient t) := by
    ext z
    rw [d.swept h z,a.swept k z]
    refine or_congr Iff.rfl (exists_congr fun s => and_congr_right fun hs => ?_)
    rw [hv s hs]
  let _ := isCompact_iff_compactSpace.mp X.compact
  let u := subset_univ (spatialImage (a.inAmbient t))
  obtain ⟨p,hp,-⟩ := image_iso (d.inAmbient t) u h.cylinderRegion_compact (d.inAmbient_injective t) he
  obtain ⟨q,hq,-⟩ := image_iso (a.inAmbient t) u k.cylinderRegion_compact (a.inAmbient_injective t) rfl
  have v := a.inAmbient_mono t
  let i := p ≪≫ q.symm
  have hi : i.hom ≫ a.inAmbient t = d.inAmbient t := by
    change (p.hom ≫ q.inv) ≫ _ = _
    refine (congrArg (fun x => (p.hom ≫ q.inv) ≫ x) hq.symm).trans ?_
    rw [Category.assoc,Iso.inv_hom_id_assoc,hp]
  refine ⟨i,(cancel_mono (a.inAmbient t)).mp ?_,(cancel_mono (a.inAmbient t)).mp ?_⟩
  · erw [Category.assoc,hi,d.incomingMap_inAmbient h,a.incomingMap_inAmbient
      k,d.translatedSlice_zero,a.translatedSlice_zero]
  · erw [Category.assoc,hi,d.outgoingMap_inAmbient h,a.outgoingMap_inAmbient k,hv t ⟨ht.1,le_rfl⟩]

end Wormholes.Source.SmoothStack.GermRep.Slice.TranslationCollar
