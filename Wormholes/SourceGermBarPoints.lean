module

public import Wormholes.SourceGermBar
public import Wormholes.SourceGermSplit

/-!
# Conjugation preserves the underlying points of the germ of spacetime
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.Conjugation

open CategoryTheory GermRep

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} (conjugation : sources.Conjugation)
variable {X Y : sources.GermRep}
local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

def baseHomeo (X : sources.GermRep) : (conjugation.barGermRep.obj X).ambient.base.space ≃ₜ
    X.ambient.base.space where
  toFun := (eqToHom (conjugation.base X.ambient)).toFun
  invFun := (eqToHom (conjugation.base X.ambient).symm).toFun
  left_inv x := by
    change (eqToHom (conjugation.base X.ambient) ≫ eqToHom (conjugation.base X.ambient).symm).toFun x = x
    rw [eqToHom_trans]
    rfl
  right_inv x := by
    change (eqToHom (conjugation.base X.ambient).symm ≫ eqToHom (conjugation.base X.ambient)).toFun x = x
    rw [eqToHom_trans]
    rfl
  continuous_toFun := (eqToHom (conjugation.base X.ambient)).continuous
  continuous_invFun := (eqToHom (conjugation.base X.ambient).symm).continuous

theorem bar_carrier (X : sources.GermRep) :
    (conjugation.barGermRep.obj X).carrier = (conjugation.baseHomeo X) ⁻¹' X.carrier := rfl

def subsetHomeo (X : sources.GermRep) : (conjugation.barGermRep.obj X).carrier ≃ₜ X.carrier :=
  (conjugation.baseHomeo X).subtype (fun _ => Iff.rfl)

@[simp] theorem subsetHomeo_val (X : sources.GermRep) (x : (conjugation.barGermRep.obj X).carrier) :
    (conjugation.subsetHomeo X x).val = conjugation.baseHomeo X x.val := rfl

theorem bar_base (f : X ⟶ Y) (x : (conjugation.barGermRep.obj X).ambient.base.space) :
    conjugation.baseHomeo Y ((conjugation.barGermRep.map f).arrow.base x) =
      f.arrow.base (conjugation.baseHomeo X x) := by
  have h : (conjugation.barGermRep.map f).arrow.base =
      eqToHom (conjugation.base X.ambient) ≫ f.arrow.base ≫ eqToHom (conjugation.base Y.ambient).symm :=
    Functor.congr_hom conjugation.overBase f.arrow
  change ((conjugation.barGermRep.map f).arrow.base ≫ eqToHom (conjugation.base Y.ambient)).toFun x = _
  erw [h, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

theorem bar_point_map (f : X ⟶ Y) (x : (conjugation.barGermRep.obj X).carrier) :
    conjugation.subsetHomeo Y (point ((germFunctor).map (conjugation.barGermRep.map f)) x) =
      point ((germFunctor).map f) (conjugation.subsetHomeo X x) := by
  apply Subtype.ext
  rw [subsetHomeo_val, point_map_val, point_map_val, subsetHomeo_val]
  exact conjugation.bar_base f x.val

theorem bar_point (f : germOf X ⟶ germOf Y) (x : (conjugation.barGermRep.obj X).carrier) :
    conjugation.subsetHomeo Y (point (X := conjugation.barGermRep.obj X) (Y := conjugation.barGermRep.obj Y)
      (conjugation.germBar.map f) x) = point f (conjugation.subsetHomeo X x) := by
  obtain ⟨T,s,hs,p,h⟩ := representative f
  have e : (germFunctor).map (conjugation.barGermRep.map s) ≫ conjugation.germBar.map f =
    (germFunctor).map (conjugation.barGermRep.map p) := by
    erw [← conjugation.germBar_map s, ← Functor.map_comp, h]
    exact conjugation.germBar_map p
  obtain ⟨y,hy,ey⟩ := ((conjugation.barGermRep_shrink s).mpr hs).2 x.property
  let z : (conjugation.barGermRep.obj T).carrier := ⟨y,hy⟩
  have ez : point ((germFunctor).map (conjugation.barGermRep.map s)) z = x := by
    apply Subtype.ext
    rw [point_map_val]
    exact ey
  erw [← ez, ← point_comp, e, conjugation.bar_point_map, conjugation.bar_point_map, ← point_comp, h]

theorem bar_image (f : germOf X ⟶ germOf Y) :
    spatialImage (S := conjugation.barGermRep.obj X) (X := conjugation.barGermRep.obj Y)
      (conjugation.germBar.map f) =
      (conjugation.baseHomeo Y) ⁻¹' spatialImage f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨conjugation.subsetHomeo X x,congrArg Subtype.val (conjugation.bar_point f x).symm⟩
  · rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := (conjugation.subsetHomeo X).surjective x
    refine ⟨z,(conjugation.baseHomeo Y).injective ?_⟩
    exact (congrArg Subtype.val (conjugation.bar_point f z)).trans hx

end Wormholes.Source.SmoothStack.Conjugation
