module

public import Wormholes.GermBundleRegion
public import Wormholes.GermClosedPair
public import Wormholes.GermXStructureInto
public import Wormholes.GermRegionFacingSplit
public import Wormholes.GermXStructureGlue

/-!
# Restriction of a region with a bundle to compact pieces

Restrict the local system by the point map of the inclusion. A map
whose image lies in a piece factors through it with its original
fiber coordinates. On the intersection the two restrictions agree
over the pushout of regions with 𝓧-structure.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open Filter Set CategoryTheory
open scoped Topology

universe v u w t
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {action : Action admissibility sheaves}
  {G : Type t} [Group G] {D : RegionWithBundle action G}
  (K : RegionWithBundle action G) {U V : Set (X K.base.region.index)}

def portion (hu : IsCompact U) (l : U ⊆ K.base.region.carrier) : RegionWithBundle action G where
  base := K.base.portion hu l
  bundle := K.bundle.pull (Region.point (K.base.admitPart hu l).val) (Region.point_continuous _)

def admitPart (hu : IsCompact U) (l : U ⊆ K.base.region.carrier) : K.portion hu l ⟶ K where
  down := K.base.admitPart hu l
  gauge _ := 1
  valid := K.bundle.pull_map _ (Region.point_continuous _)

variable {K}

def liftPart (f : D ⟶ K) {hu : IsCompact U} {l : U ⊆ K.base.region.carrier}
    (g : D.base ⟶ K.base.portion hu l) (e : g ≫ K.base.admitPart hu l = f.down) :
    D ⟶ K.portion hu l where
  down := g
  gauge := f.gauge
  valid := by
    have h := f.valid
    rw [← e, StructuredRegion.comp_val] at h
    intro x
    filter_upwards [h x] with y hy
    rw [Region.point_comp, Region.point_comp] at hy
    exact hy

theorem liftPart_admitPart (f : D ⟶ K) {hu : IsCompact U} {l : U ⊆ K.base.region.carrier}
    (g : D.base ⟶ K.base.portion hu l) (e : g ≫ K.base.admitPart hu l = f.down) :
    liftPart f g e ≫ K.admitPart hu l = f :=
  hom_ext e (fun x => one_mul (f.gauge x))

theorem factor_part (f : D ⟶ K) (hu : IsCompact U) (l : U ⊆ K.base.region.carrier)
    (hf : Region.image f.down.val ⊆ U) :
    ∃ g : D ⟶ K.portion hu l, g ≫ K.admitPart hu l = f := by
  obtain ⟨g, e⟩ := StructuredRegion.factor_part f.down hu l hf
  exact ⟨liftPart f g e, liftPart_admitPart f g e⟩

private theorem closed_incl {i : I} [T2Space (X i)] {s w : Set (X i)}
    (hs : IsCompact s) (hw : IsCompact w) (l : s ⊆ w) :
    Topology.IsClosedEmbedding (Region.point (Region.incl (admissibility := admissibility) (hs := hs)
      (ht := hw) l)) := by
  let : CompactSpace (Region.piece admissibility s hs).carrier := isCompact_iff_compactSpace.mp hs
  let : T2Space (Region.piece admissibility w hw).carrier := inferInstanceAs (T2Space w)
  exact (Region.point_continuous _).isClosedEmbedding (Region.injective_incl _)

private theorem pair_inclusions {i : I} [T2Space (X i)] {s t w : Set (X i)}
    (hs : IsCompact s) (ht : IsCompact t) (hw : IsCompact w)
    (l : s ⊆ w) (r : t ⊆ w) (e : s ∪ t = w) :
    ClosedPair
      (Region.point (Region.incl (admissibility := admissibility) (hs := hs.inter ht)
        (ht := hs) inter_subset_left))
      (Region.point (Region.incl (ht := ht) inter_subset_right))
      (Region.point (Region.incl (ht := hw) l)) (Region.point (Region.incl r)) := by
  refine ⟨closed_incl _ _ _, closed_incl _ _ _, closed_incl _ _ _, closed_incl _ _ _, ?_, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    erw [Region.point_incl, Region.point_incl, Region.point_incl, Region.point_incl]
  · intro x
    have hx : x.val ∈ s ∪ t := e.symm ▸ (show x.val ∈ w from x.property)
    rcases hx with h | h
    · exact Or.inl ⟨⟨x.val, h⟩, Subtype.ext (Region.point_incl l _)⟩
    · exact Or.inr ⟨⟨x.val, h⟩, Subtype.ext (Region.point_incl r _)⟩
  · intro x y he
    have h := congrArg Subtype.val he
    erw [Region.point_incl, Region.point_incl] at h
    let z : (s ∩ t : Set (X i)) := ⟨x.val, x.property, h.symm ▸ (show y.val ∈ t from y.property)⟩
    exact ⟨z, Subtype.ext (Region.point_incl _ _),
      Subtype.ext ((Region.point_incl _ _).trans h)⟩

variable (K)

theorem overlap_parts (hu : IsCompact U) (hv : IsCompact V)
    (l : U ⊆ K.base.region.carrier) (r : V ⊆ K.base.region.carrier)
    (e : U ∪ V = K.base.region.carrier) [T2Space (X K.base.region.index)] :
    ∃ (C : RegionWithBundle action G) (a : C ⟶ K.portion hu l) (b : C ⟶ K.portion hv r),
      a ≫ K.admitPart hu l = b ≫ K.admitPart hv r ∧
      IsPushout a.down b.down (K.admitPart hu l).down (K.admitPart hv r).down ∧
      ClosedPair (Region.point a.down.val) (Region.point b.down.val)
        (Region.point (K.admitPart hu l).down.val) (Region.point (K.admitPart hv r).down.val) ∧
      Region.image a.down.val = U ∩ V ∧ Region.image b.down.val = U ∩ V ∧
      ((∀ᶠ x in 𝓝ˢ (U ∩ V), x ∈ U ∪ V) → Region.Facing a.down.val b.down.val) := by
  let h := inter_subset_left (t := V) |>.trans l
  let C := K.portion (hu.inter hv) h
  let f := K.admitPart (hu.inter hv) h
  let a : C.base ⟶ K.base.portion hu l :=
    StructuredRegion.incl (hs := hu.inter hv) (ht := hu) inter_subset_left
      (SectionGerm.restrict_restrict K.base.xStructure l inter_subset_left)
  let b : C.base ⟶ K.base.portion hv r :=
    StructuredRegion.incl (hs := hu.inter hv) (ht := hv) inter_subset_right
      (SectionGerm.restrict_restrict K.base.xStructure r inter_subset_right)
  have ha : a ≫ K.base.admitPart hu l = f.down :=
    StructuredRegion.hom_ext (Region.incl_comp (hs := hu.inter hv) (ht := hu)
      (hu := K.base.region.compact) inter_subset_left l)
  have hb : b ≫ K.base.admitPart hv r = f.down :=
    StructuredRegion.hom_ext (Region.incl_comp (hs := hu.inter hv) (ht := hv)
      (hu := K.base.region.compact) inter_subset_right r)
  refine ⟨C, liftPart f a ha, liftPart f b hb,
    (liftPart_admitPart f a ha).trans (liftPart_admitPart f b hb).symm, ?_, ?_, ?_, ?_, ?_⟩
  · exact StructuredRegion.restricted_pushout action K.base.region.compact K.base.xStructure hu hv (hu.inter hv)
      l r e inter_subset_left inter_subset_right rfl
  · exact pair_inclusions (admissibility := admissibility) hu hv K.base.region.compact l r e
  · exact Region.image_incl (admissibility := admissibility) (hs := hu.inter hv) (ht := hu) inter_subset_left
  · exact Region.image_incl (admissibility := admissibility) (hs := hu.inter hv) (ht := hv) inter_subset_right
  · exact Region.facing_inter (admissibility := admissibility) (hs := hu) (ht := hv) (hu.inter hv)

end Wormholes.Spatial.Germ.RegionWithBundle
