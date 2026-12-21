module

public import Wormholes.SourceTraceComponentsTwist
public import Wormholes.SourceTraceComponentsLift
public import Wormholes.SourceCylinderModels
public import Wormholes.SourceCylinderModelTwist
public import Wormholes.SourceReflectionSquare

/-!
# The twist in the ordinary trace of a cylinder (3.28)

Compose the reflections for B and B̄ on the product with time translations.
This 𝓧-automorphism covers the identity on points. On the germ at
time zero it induces the twist θ_B, so its square is the identity
on the germ by (3.20) and everywhere by time translation. It gives
the 𝓧-identification at the ends of the cylinder in (B.26).
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Wormholes.Spatial Wormholes.Spatial.Germ Outward Outward.ComponentMaps

universe u v h v' u' b z k w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}

local notation "germOf" => Functor.obj (germs sources)

namespace TimeTranslationsOnProduct

/-- A symmetry of the 𝓧-structure invariant under time translations over the identity diffeomorphism. -/
structure VerticalAut {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] (translations :
    TimeTranslationsOnProduct sources SpatialFactor) where
  iso : translations.ambient ≅ translations.ambient
  fixed : ∀ x, iso.hom.base x = x
  comm : ∀ t, translations.timeTranslation t ≫ iso.hom = iso.hom ≫ translations.timeTranslation t

namespace VerticalAut

variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {translations :
  TimeTranslationsOnProduct sources SpatialFactor} (a : translations.VerticalAut)

/-- Restrict the actual 𝓧-isomorphism to the zero slice. -/
def zeroSlice : translations.zeroSlice ≅ translations.zeroSlice :=
  Reflect.restrictIso a.iso (by intro x; rw [a.fixed])

theorem fixed_zeroSlice (x : translations.zeroSlice.carrier) :
    point ((germs sources).map a.zeroSlice.hom) x = x := by
  apply Subtype.ext
  rw [point_map_val]
  exact a.fixed x.val

/-- Equivariance makes the vertical lift unique once its germ is fixed. -/
theorem ext {a b : translations.VerticalAut}
    (h : (germs sources).map a.zeroSlice.hom = (germs sources).map b.zeroSlice.hom) : a = b := by
  have e := ext_of_zeroSlice translations.timeTranslation a.comm b.comm h
  have hi : a.iso = b.iso := Iso.ext (congrArg Hom.arrow e)
  cases a
  cases b
  cases hi
  rfl

/-- An order-two relation at the common boundary propagates to the whole cylinder. -/
theorem square_of_zeroSlice
    (h : (germs sources).map a.zeroSlice.hom ≫ (germs sources).map a.zeroSlice.hom =
      𝟙 (germOf translations.zeroSlice)) :
    a.iso.hom ≫ a.iso.hom = 𝟙 translations.ambient := by
  rw [← Functor.map_comp, ← (germs sources).map_id] at h
  refine congrArg Hom.arrow (ext_of_zeroSlice translations.timeTranslation ?_ ?_ h)
  · intro t
    change translations.timeTranslation t ≫ a.iso.hom ≫ a.iso.hom = (a.iso.hom ≫ a.iso.hom) ≫
      translations.timeTranslation t
    rw [← Category.assoc, a.comm, Category.assoc, a.comm, Category.assoc]
  · intro t
    exact (Category.comp_id _).trans (Category.id_comp _).symm

def deck (t : ℝ) : translations.ambient ≅ translations.ambient := a.iso ≪≫ translations.timeTranslationIso t

theorem deck_coord (t : ℝ) (x : translations.ambient.base.space) :
    translations.coordinates ((a.deck t).hom.base x) = (t + (translations.coordinates x).1,
      (translations.coordinates x).2) := by
  change translations.coordinates ((translations.timeTranslation t).base (a.iso.hom.base x)) = _
  rw [a.fixed, translations.coord]

theorem deck_square (h : a.iso.hom ≫ a.iso.hom = 𝟙 translations.ambient) (t : ℝ) :
    (a.deck t).hom ≫ (a.deck t).hom = translations.timeTranslation (t+t) := by
  change (a.iso.hom ≫ translations.timeTranslation t) ≫ a.iso.hom ≫ translations.timeTranslation t = _
  rw [Category.assoc, ← Category.assoc (translations.timeTranslation _), a.comm, Category.assoc,
    ← Category.assoc, h, Category.id_comp, translations.comp]

/-- Regard the restriction of the deck transformation as the second
inclusion of the slice at time zero into the compact fundamental domain. -/
def deckInclusion {t : ℝ} (ht : 0 < t) : translations.zeroSlice ⟶ translations.cylinderRegion t :=
  a.zeroSlice.hom ≫ translations.outgoingInclusion ht

theorem deckInclusion_arrow {t : ℝ} (ht : 0 < t) : (a.deckInclusion ht).arrow = (a.deck t).hom := rfl

theorem deckInclusion_germ {t : ℝ} (ht : 0 < t) :
    (germs sources).map (a.deckInclusion ht) = (germs sources).map a.zeroSlice.hom ≫ translations.finish ht :=
  (germs sources).map_comp _ _

end VerticalAut
end TimeTranslationsOnProduct

namespace Bordism.CylinderModels
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {conjugation : sources.Conjugation} {hermitianData : Boundary.HermitianData Component}
  {eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel}
    {et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel}
  (cylinderModels : CylinderModels.{u,v,h,v',u',z,k,w,b} conjugation hermitianData sliceFunctor eb et)
    (B : Boundary.{w} Component)

local notation "barB" => Functor.obj (Boundary.map hermitianData.bar)

/-- The lift is defined before imposing the equations for ρ and θ. -/
def liftTwist : (cylinderModels.model B).translations.VerticalAut where
  iso := (cylinderModels.reflect B).reflectTwice (cylinderModels.reflect (barB B)) (cylinderModels.conjugate B)
  fixed := (cylinderModels.reflect B).reflectTwice_fixed (cylinderModels.reflect (barB B))
    (cylinderModels.conjugate B)
  comm := (cylinderModels.reflect B).reflectTwice_commutes (cylinderModels.reflect (barB B))
    (cylinderModels.conjugate B)

theorem liftTwist_zeroSlice :
    (germs sources).map (cylinderModels.liftTwist B).zeroSlice.hom =
      ((cylinderModels.model B).sliceTwist hermitianData).hom := by
  let r := cylinderModels.reflect B
  let r' := cylinderModels.reflect (barB B)
  let c := cylinderModels.conjugate B
  have h : (cylinderModels.liftTwist B).zeroSlice.hom = (r.reflectTwiceOnSlice r' c).hom :=
    hom_ext (r.reflectTwiceOnSlice_arrow r' c).symm
  rw [h, r.reflectTwiceOnSlice_map]
  apply (cylinderModels.model B).origin_ext
  refine Eq.trans ?_ ((cylinderModels.model B).origin_act (Boundary.twist hermitianData.twistIso B)).symm
  exact daggerLeg_twist (forgetArrowOfTime hermitianData sliceFunctor et) conjugation.germReflection
    (barComparison sliceFunctor conjugation hermitianData eb)
    conjugation.germBar_square (bar_twice sliceFunctor conjugation hermitianData eb)
      (cylinderModels.model B).origin (cylinderModels.model (barB B)).origin
    r.zeroSlice.hom r'.zeroSlice.hom c.zeroSlice (cylinderModels.hermitian B) (cylinderModels.hermitian
      (barB B)) (cylinderModels.compatibleBar B)

theorem liftTwist_square (hs : ∀ X, hermitianData.twistIso.hom.app X ≫ hermitianData.twistIso.hom.app X = 𝟙 X) :
    (cylinderModels.liftTwist B).iso.hom ≫ (cylinderModels.liftTwist B).iso.hom =
      𝟙 (cylinderModels.model B).translations.ambient := by
  apply TimeTranslationsOnProduct.VerticalAut.square_of_zeroSlice
  rw [cylinderModels.liftTwist_zeroSlice]
  let u := Boundary.twist hermitianData.twistIso B
  change (cylinderModels.model B).act u ≫ (cylinderModels.model B).act u = _
  have e : u ≫ u = 𝟙 B := Boundary.twist_invol hermitianData.twistIso (fun i => Iso.ext (hs i)) B
  rw [← CylinderModel.act_comp, e, CylinderModel.act_id]

theorem twist_fixed (x : (cylinderModels.model B).translations.zeroSlice.carrier) :
    point ((cylinderModels.model B).sliceTwist hermitianData).hom x = x := by
  rw [← cylinderModels.liftTwist_zeroSlice]
  exact (cylinderModels.liftTwist B).fixed_zeroSlice x

/-- The first map in the ordinary trace is the restriction of the deck
generator, including the identification of the 𝓧-structure over translation. -/
theorem thermalIdentification {t : ℝ} (ht : 0 < t) :
    (germs sources).map ((cylinderModels.liftTwist B).deckInclusion ht) =
      ((cylinderModels.model B).sliceTwist hermitianData).hom ≫ (cylinderModels.model B).translations.finish
        ht := by
  rw [TimeTranslationsOnProduct.VerticalAut.deckInclusion_germ, cylinderModels.liftTwist_zeroSlice]

end Bordism.CylinderModels
end Wormholes.Source.SmoothStack.GermRep
