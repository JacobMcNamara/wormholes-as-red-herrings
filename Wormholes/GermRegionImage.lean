module

public import Wormholes.GermRegionPoints
public import Wormholes.GermRegionInclusion

/-!
# The compact image of a region

The map on points of a region is continuous and its image is
compact. We can restrict the target to this image using the same
representative, even when the source region is empty.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open CategoryTheory Filter
open scoped Topology

universe v u

variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B C : Region admissibility}

def image (f : A ⟶ B) : Set (X B.index) :=
  Set.range fun x : A.carrier => (point f x).val

theorem image_subset (f : A ⟶ B) : image f ⊆ B.carrier := by
  rintro _ ⟨x,rfl⟩
  exact (point f x).property

theorem point_continuous (f : A ⟶ B) : Continuous (point f) := by
  obtain ⟨p,rfl⟩ := presentation f
  apply continuous_induced_rng.mpr
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨g,eg,_,hg⟩ := p.localMap x x.property
  have hv : ContinuousAt (Subtype.val : A.carrier → X A.index) x :=
    continuous_subtype_val.continuousAt
  apply ((admissibility.continuous hg.self_of_nhds).comp hv).congr
  filter_upwards [hv.tendsto.eventually eg] with y hy
  exact Option.some.inj (hy.symm.trans (point_mk p y))

theorem image_compact (f : A ⟶ B) : IsCompact (image f) := by
  let : CompactSpace A.carrier := isCompact_iff_compactSpace.mp A.compact
  exact isCompact_range (continuous_subtype_val.comp (point_continuous f))

theorem image_comp (f : A ⟶ B) (g : B ⟶ C) :
    image (f ≫ g) = (fun y : B.carrier => (point g y).val) '' (Subtype.val ⁻¹' image f) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨point f x,⟨x,rfl⟩,congrArg Subtype.val (point_comp f g x).symm⟩
  · rintro ⟨y,⟨x,hx⟩,rfl⟩
    have he : point f x = y := Subtype.ext hx
    exact ⟨x,congrArg Subtype.val ((point_comp f g x).trans (congrArg (point g) he))⟩

theorem point_incl {i : I} {s t : Set (X i)} {hs : IsCompact s} {ht : IsCompact t}
    (h : s ⊆ t) (x : s) :
    (point (incl (admissibility := admissibility) (hs := hs) (ht := ht) h) x).val = x.val := by
  let p : Rep (piece admissibility s hs) (piece admissibility t ht) :=
    Rep.ofMap id (fun _ hx => h hx) fun _ _ => Eventually.of_forall admissibility.identity
  exact Option.some.inj (point_mk p x).symm

/-- Restrict the target region without changing the representative. -/
def toImageRep (f : A ⟶ B) : Rep A (piece admissibility (image f) (image_compact f)) where
  run := (presentation f).choose.run
  localMap x hx := by
    obtain ⟨g,eg,_,hg⟩ := (presentation f).choose.localMap x hx
    refine ⟨g,eg,⟨⟨x,hx⟩,?_⟩,hg⟩
    have he := point_mk (presentation f).choose ⟨x,hx⟩
    rw [(presentation f).choose_spec] at he
    exact Option.some.inj (he.symm.trans eg.self_of_nhds)

def toImage (f : A ⟶ B) : A ⟶ piece admissibility (image f) (image_compact f) :=
  mk (toImageRep f)

theorem toImage_incl (f : A ⟶ B) :
    toImage f ≫ incl (ht := B.compact) (image_subset f) = f := by
  refine Eq.trans ?_ (presentation f).choose_spec
  unfold toImage incl map
  rw [mk_comp]
  apply mk_eq.mpr
  intro x _
  apply Eventually.of_forall
  intro y
  change ((presentation f).choose.run y).bind some = (presentation f).choose.run y
  cases (presentation f).choose.run y <;> rfl

theorem point_toImage (f : A ⟶ B) (x : A.carrier) :
    (point (toImage f) x).val = (point f x).val := by
  have he := point_mk (presentation f).choose x
  rw [(presentation f).choose_spec] at he
  exact Option.some.inj ((point_mk (toImageRep f) x).symm.trans he)

theorem toImage_surjective (f : A ⟶ B) : Function.Surjective (point (toImage f)) := by
  rintro ⟨y,⟨x,hx⟩⟩
  exact ⟨x,Subtype.ext ((point_toImage f x).trans hx)⟩

theorem toImage_bijective (f : A ⟶ B) (h : Function.Injective (point f)) :
    Function.Bijective (point (toImage f)) := by
  refine ⟨?_,toImage_surjective f⟩
  intro x y he
  apply h
  apply Subtype.ext
  exact (point_toImage f x).symm.trans ((congrArg Subtype.val he).trans (point_toImage f y))

end Wormholes.Spatial.Germ.Region
