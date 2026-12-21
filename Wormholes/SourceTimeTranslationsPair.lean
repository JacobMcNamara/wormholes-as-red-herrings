module

public import Wormholes.SourceTimeTranslations
public import Wormholes.SourceGermImagePushout
public import Wormholes.SourceGermEmpty
public import Wormholes.SpatialGluingAndUnion

/-!
# Disjoint unions of products with time translations

An inclusion is an injective 𝓧-preserving local diffeomorphism that
preserves time and intertwines the translations. A pair of inclusions
with disjoint images covering the target exhibits the product for a
disjoint union. Restriction gives inclusions of the time-zero slices
and of the regions between times 0 and t.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

open CategoryTheory Set Wormholes.Spatial.Germ

universe u v h v' u' b c d
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {SpatialFactor : Type b} {P' : Type c} {R : Type d}
  [TopologicalSpace SpatialFactor] [TopologicalSpace P'] [TopologicalSpace R]

local notation "germOf" => Functor.obj (germs sources)

structure Inclusion (translations₁ : TimeTranslationsOnProduct sources SpatialFactor) (translations₂ :
    TimeTranslationsOnProduct sources R) where
  app : translations₁.ambient ⟶ translations₂.ambient
  injective : Function.Injective app.base.toFun
  comm : ∀ t, translations₁.timeTranslation t ≫ app = app ≫ translations₂.timeTranslation t
  time : ∀ x, (translations₂.coordinates (app.base x)).1 = (translations₁.coordinates x).1

structure Pair (translations₁ : TimeTranslationsOnProduct sources SpatialFactor) (translations₃ :
    TimeTranslationsOnProduct sources P') (translations₂ : TimeTranslationsOnProduct sources R) where
  leftInclusion : translations₁.Inclusion translations₂
  rightInclusion : translations₃.Inclusion translations₂
  disjoint : Disjoint (range leftInclusion.app.base.toFun) (range rightInclusion.app.base.toFun)
  cover : ∀ x, x ∈ range leftInclusion.app.base.toFun ∨ x ∈ range rightInclusion.app.base.toFun

variable {translations₁ : TimeTranslationsOnProduct sources SpatialFactor} {translations₃ :
  TimeTranslationsOnProduct sources P'} {translations₂ : TimeTranslationsOnProduct sources R}

namespace Inclusion
variable (i : translations₁.Inclusion translations₂)

theorem zeroSlice_iff (x : translations₁.ambient.base.space) : i.app.base x ∈ translations₂.zeroSlice.carrier ↔
    x ∈ translations₁.zeroSlice.carrier := by
  change (translations₂.coordinates (i.app.base x)).1 = 0 ↔ (translations₁.coordinates x).1 = 0
  rw [i.time]

theorem cylinderRegion_iff (t : ℝ) (x : translations₁.ambient.base.space) :
    i.app.base x ∈ (translations₂.cylinderRegion t).carrier ↔ x ∈ (translations₁.cylinderRegion t).carrier := by
  change (translations₂.coordinates (i.app.base x)).1 ∈ Icc 0 t ↔ (translations₁.coordinates x).1 ∈ Icc 0 t
  rw [i.time]

def zeroSliceArrow : translations₁.zeroSlice ⟶ translations₂.zeroSlice := ⟨i.app, fun x =>
    (i.zeroSlice_iff x).mpr⟩

def cylinderRegionArrow (t : ℝ) : translations₁.cylinderRegion t ⟶ translations₂.cylinderRegion t := ⟨i.app,
    fun x => (i.cylinderRegion_iff t x).mpr⟩

def zeroSlice : germOf translations₁.zeroSlice ⟶ germOf translations₂.zeroSlice :=
    (germs sources).map i.zeroSliceArrow

def cylinderRegion (t : ℝ) : germOf (translations₁.cylinderRegion t) ⟶ germOf (translations₂.cylinderRegion
    t) := (germs sources).map (i.cylinderRegionArrow t)

theorem start {t : ℝ} (ht : 0 < t) : translations₁.start ht ≫ i.cylinderRegion t = i.zeroSlice ≫
    translations₂.start ht := by
  unfold TimeTranslationsOnProduct.start cylinderRegion zeroSlice
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (germs sources).map
    (hom_ext ((Category.id_comp i.app).trans (Category.comp_id i.app).symm))

theorem finish {t : ℝ} (ht : 0 < t) : translations₁.finish ht ≫ i.cylinderRegion t = i.zeroSlice ≫
    translations₂.finish ht := by
  unfold TimeTranslationsOnProduct.finish cylinderRegion zeroSlice
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (germs sources).map (hom_ext (i.comm t))

theorem point_zeroSlice (x : translations₁.zeroSlice.carrier) : (point i.zeroSlice x).val = i.app.base x.val :=
  point_map_val i.zeroSliceArrow x

theorem point_cylinderRegion (t : ℝ) (x : (translations₁.cylinderRegion t).carrier) :
    (point (i.cylinderRegion t) x).val = i.app.base x.val :=
  point_map_val (i.cylinderRegionArrow t) x

theorem zeroSlice_injective : Function.Injective (point i.zeroSlice) := by
  intro x y e
  exact Subtype.ext (i.injective ((i.point_zeroSlice x).symm.trans
    ((congrArg Subtype.val e).trans (i.point_zeroSlice y))))

theorem cylinderRegion_injective (t : ℝ) : Function.Injective (point (i.cylinderRegion t)) := by
  intro x y e
  exact Subtype.ext (i.injective ((i.point_cylinderRegion t x).symm.trans
    ((congrArg Subtype.val e).trans (i.point_cylinderRegion t y))))

theorem image_zeroSlice : spatialImage i.zeroSlice = translations₂.zeroSlice.carrier ∩ range
    i.app.base.toFun := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(point i.zeroSlice z).property,z.val,(i.point_zeroSlice z).symm⟩
  · rintro ⟨h,x,rfl⟩
    exact ⟨⟨x,(i.zeroSlice_iff x).mp h⟩,i.point_zeroSlice _⟩

theorem image_cylinderRegion (t : ℝ) :
    spatialImage (i.cylinderRegion t) = (translations₂.cylinderRegion t).carrier ∩ range i.app.base.toFun := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(point (i.cylinderRegion t) z).property,z.val,(i.point_cylinderRegion t z).symm⟩
  · rintro ⟨h,x,rfl⟩
    exact ⟨⟨x,(i.cylinderRegion_iff t x).mp h⟩,i.point_cylinderRegion t _⟩

end Inclusion

namespace Pair
variable (j : translations₁.Pair translations₃ translations₂)

def coneOfImages {X Y : sources.GermRep} {S : Set translations₂.ambient.base.space}
    (l : germOf X ⟶ germOf (onSet translations₂.ambient S)) (r : germOf Y ⟶
      germOf (onSet translations₂.ambient S))
    (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier)
    (hl : Function.Injective (point l)) (hr : Function.Injective (point r))
    (el : spatialImage l = S ∩ range j.leftInclusion.app.base.toFun)
    (er : spatialImage r = S ∩ range j.rightInclusion.app.base.toFun) :
    Outward.UnionCone (germOf X) (germOf Y) where
  apex := germOf (onSet translations₂.ambient S)
  leftMap := l
  rightMap := r
  universal := by
    intro Z f g
    let ini := emptyGermRepInitial sources
    let p := (germs sources).map (emptyHom X)
    let q := (germs sources).map (emptyHom Y)
    have hp : Function.Injective (point p) := fun x => x.property.elim
    have hu : S = spatialImage l ∪ spatialImage r := by
      rw [el,er]
      ext x
      exact ⟨fun h => (j.cover x).imp (fun a => ⟨h,a⟩) (fun b => ⟨h,b⟩),
        fun h => h.elim And.left And.left⟩
    have hd : spatialImage (p ≫ l) = spatialImage l ∩ spatialImage r := by
      rw [el,er]
      ext x
      constructor
      · rintro ⟨z,_⟩
        exact z.property.elim
      · exact fun h => (disjoint_left.mp j.disjoint h.1.2 h.2.2).elim
    have po := germGluingSquare_of_images (show p ≫ l = q ≫ r from ini.hom_ext _ _)
      isCompact_empty hx hy hl hr hp hu hd
    obtain ⟨k,hk,hk'⟩ := po.exists_desc f g (ini.hom_ext _ _)
    exact ⟨k,⟨hk,hk'⟩,fun _ e => po.hom_ext (e.1.trans hk.symm) (e.2.trans hk'.symm)⟩

variable [CompactSpace SpatialFactor] [CompactSpace P']

def zeroSliceCone : Outward.UnionCone (germOf translations₁.zeroSlice) (germOf translations₃.zeroSlice) :=
  j.coneOfImages j.leftInclusion.zeroSlice j.rightInclusion.zeroSlice translations₁.compact_zeroSlice
    translations₃.compact_zeroSlice
    j.leftInclusion.zeroSlice_injective j.rightInclusion.zeroSlice_injective j.leftInclusion.image_zeroSlice
      j.rightInclusion.image_zeroSlice

def cone (t : ℝ) : Outward.UnionCone (germOf (translations₁.cylinderRegion t))
    (germOf (translations₃.cylinderRegion t)) :=
  j.coneOfImages (j.leftInclusion.cylinderRegion t) (j.rightInclusion.cylinderRegion t)
    (translations₁.compact_cylinderRegion t) (translations₃.compact_cylinderRegion t)
    (j.leftInclusion.cylinderRegion_injective t) (j.rightInclusion.cylinderRegion_injective t)
      (j.leftInclusion.image_cylinderRegion t) (j.rightInclusion.image_cylinderRegion t)

end Pair

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct
