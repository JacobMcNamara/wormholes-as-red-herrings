module

public import Wormholes.SourceTimeTranslations
public import Wormholes.SourceGermImagePushout

/-!
# Concatenation of intervals in the product with time translations

The translation law in the total category identifies the maps of germs of spacetime
on the common slice and at the final endpoint. The images of the pieces
then determine the pushout in the germ category.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

open CategoryTheory Set

universe u v h v' u' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]
  (translations : TimeTranslationsOnProduct sources SpatialFactor) {s t : ℝ}

local notation "germOf" => Functor.obj (germs sources)

def firstCylinder (s : ℝ) (ht : 0 < t) : translations.cylinderRegion s ⟶ translations.cylinderRegion (s + t) :=
  enlarge translations.ambient (by
    intro x hx
    change (translations.coordinates x).1 ∈ Icc 0 s at hx
    exact ⟨hx.1, hx.2.trans (le_add_of_nonneg_right ht.le)⟩)

def secondCylinder (hs : 0 < s) (t : ℝ) : translations.cylinderRegion t ⟶ translations.cylinderRegion (s +
    t) where
  arrow := translations.timeTranslation s
  valid := by
    intro x hx
    change (translations.coordinates x).1 ∈ Icc 0 t at hx
    change (translations.coordinates ((translations.timeTranslation s).base x)).1 ∈ Icc 0 (s + t)
    rw [translations.coord]
    exact ⟨add_nonneg hs.le hx.1, add_le_add_right hx.2 s⟩

def left (_hs : 0 < s) (ht : 0 < t) : germOf (translations.cylinderRegion s) ⟶
    germOf (translations.cylinderRegion (s + t)) :=
  (germs sources).map (translations.firstCylinder s ht)

def right (hs : 0 < s) (_ht : 0 < t) : germOf (translations.cylinderRegion t) ⟶
    germOf (translations.cylinderRegion (s + t)) :=
  (germs sources).map (translations.secondCylinder hs t)

variable (hs : 0 < s) (ht : 0 < t)

theorem start_left : translations.start hs ≫ translations.left hs ht = translations.start (add_pos hs ht) := by
  unfold start left
  rw [← Functor.map_comp]
  exact congrArg (germs sources).map (hom_ext (Category.id_comp _))

theorem finish_right : translations.finish ht ≫ translations.right hs ht = translations.finish
    (add_pos hs ht) := by
  unfold finish right
  rw [← Functor.map_comp]
  exact congrArg (germs sources).map (hom_ext (translations.comp t s))

theorem finish_left : translations.finish hs ≫ translations.left hs ht = translations.start ht ≫
    translations.right hs ht := by
  unfold start finish left right
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (germs sources).map
    (hom_ext ((Category.comp_id (translations.timeTranslation s)).trans (Category.id_comp
      (translations.timeTranslation s)).symm))

theorem point_left (x : (translations.cylinderRegion s).carrier) :
    (point (translations.left hs ht) x).val = x.val :=
  point_map_val _ _

theorem point_right (x : (translations.cylinderRegion t).carrier) :
    (point (translations.right hs ht) x).val = (translations.timeTranslation s).base x.val :=
  point_map_val _ _

theorem left_injective : Function.Injective (point (translations.left hs ht)) := by
  intro x y e
  exact Subtype.ext ((translations.point_left hs ht x).symm.trans
    ((congrArg Subtype.val e).trans (translations.point_left hs ht y)))

theorem right_injective : Function.Injective (point (translations.right hs ht)) := by
  intro x y e
  apply Subtype.ext
  exact translations.timeTranslation_injective s ((translations.point_right hs ht x).symm.trans
    ((congrArg Subtype.val e).trans (translations.point_right hs ht y)))

theorem image_left : spatialImage (translations.left hs ht) = (translations.cylinderRegion s).carrier := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    dsimp only
    erw [translations.point_left]
    exact z.property
  · exact fun hx => ⟨⟨x, hx⟩, translations.point_left hs ht _⟩

theorem image_right :
    spatialImage (translations.right hs ht) = {x | (translations.coordinates x).1 ∈ Icc s (s + t)} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    have hz : (translations.coordinates z.val).1 ∈ Icc 0 t := z.property
    change (translations.coordinates (point (translations.right hs ht) z).val).1 ∈ Icc s (s + t)
    rw [translations.point_right, translations.coord]
    exact ⟨le_add_of_nonneg_right hz.1, add_le_add_right hz.2 s⟩
  · intro hx
    change (translations.coordinates x).1 ∈ Icc s (s + t) at hx
    let z := translations.coordinates.symm ((translations.coordinates x).1 - s, (translations.coordinates x).2)
    have hz : translations.coordinates z = ((translations.coordinates x).1 - s,
      (translations.coordinates x).2) := translations.coordinates.apply_symm_apply _
    have hz' : z ∈ (translations.cylinderRegion t).carrier := by
      change (translations.coordinates z).1 ∈ Icc 0 t
      rw [hz]
      exact ⟨sub_nonneg.mpr hx.1, sub_le_iff_le_add'.mpr hx.2⟩
    refine ⟨⟨z, hz'⟩, (translations.point_right hs ht _).trans ?_⟩
    apply translations.coordinates.injective
    change translations.coordinates ((translations.timeTranslation s).base z) = translations.coordinates x
    rw [translations.coord, hz, add_sub_cancel]

theorem image_finish_left :
    spatialImage (translations.finish hs ≫ translations.left hs ht) = {x | (translations.coordinates x).1 =
      s} := by
  have he : spatialImage (translations.finish hs ≫ translations.left hs ht) =
    spatialImage (translations.finish hs) := by
    unfold spatialImage
    exact congrArg Set.range (funext fun z => by rw [point_comp, translations.point_left])
  exact he.trans (translations.image_finish hs)

theorem add_pushout [CompactSpace SpatialFactor] :
    IsPushout (translations.finish hs) (translations.start ht) (translations.left hs ht)
      (translations.right hs ht) := by
  refine germGluingSquare_of_images (translations.finish_left hs ht) translations.compact_zeroSlice
    (translations.compact_cylinderRegion s) (translations.compact_cylinderRegion t)
      (translations.left_injective hs ht)
    (translations.right_injective hs ht) (translations.finish_injective hs) ?_ ?_
  · rw [translations.image_left, translations.image_right]
    ext x
    change (translations.coordinates x).1 ∈ Icc 0 (s + t) ↔ (translations.coordinates x).1 ∈ Icc 0 s ∨
      (translations.coordinates x).1 ∈ Icc s (s + t)
    constructor
    · intro h
      exact (le_total (translations.coordinates x).1 s).imp (fun a => ⟨h.1, a⟩) (fun a => ⟨a, h.2⟩)
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans (le_add_of_nonneg_right ht.le)⟩
      · exact ⟨hs.le.trans h.1, h.2⟩
  · rw [translations.image_finish_left, translations.image_left, translations.image_right]
    ext x
    change (translations.coordinates x).1 = s ↔ (translations.coordinates x).1 ∈ Icc 0 s ∧
      (translations.coordinates x).1 ∈ Icc s (s + t)
    constructor
    · intro he
      rw [he]
      exact ⟨right_mem_Icc.mpr hs.le, left_mem_Icc.mpr (le_add_of_nonneg_right ht.le)⟩
    · exact fun h => le_antisymm h.1.2 h.2.1

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct
