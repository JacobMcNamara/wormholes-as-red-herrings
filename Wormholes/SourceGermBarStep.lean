module

public import Wormholes.SourceGermTimeTranslations
public import Wormholes.SourceGermBarPoints
public import Wormholes.SourceLocalBarShift

/-!
# Conjugating the germ of a time translation

Conjugation identifies the domain of a translated chart with the
conjugate of the original domain. Use the same subset under this
identification before passing to germs.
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
local notation "germFunctor" => germs sources
local notation "germOn" => onSet N


variable (conjugation : sources.Conjugation) {X : sources.GermRep}

private theorem valid_original {Z : sources.XManifold} (e : X.ambient ≅ conjugation.bar.obj Z) (u : Z ⟶ N)
    (p : X ⟶ conjugation.barGermRep.obj (germOn K)) (hp : p.arrow = e.hom ≫ conjugation.bar.map u) :
    MapsTo u.base.toFun ((e.hom.base ≫ eqToHom (conjugation.base Z)).toFun '' X.carrier) K := by
  rintro _ ⟨x,hx,rfl⟩
  have hv : (p.arrow.base ≫ eqToHom (conjugation.base N)).toFun x ∈ K := p.valid hx
  have hu : (conjugation.bar.map u).base =
      eqToHom (conjugation.base Z) ≫ u.base ≫ eqToHom (conjugation.base N).symm :=
        Functor.congr_hom conjugation.overBase u
  rw [hp] at hv
  change ((e.hom.base ≫ (conjugation.bar.map u).base) ≫ eqToHom (conjugation.base N)).toFun x ∈ K at hv
  simp only [hu,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id] at hv
  exact hv

variable [Nonempty N.base.space] [T2Space SpatialFactor] [SecondCountableTopology SpatialFactor]

theorem map_bar_translateGerm (p : X ⟶ conjugation.barGermRep.obj (germOn K))
    (q : X ⟶ conjugation.barGermRep.obj (germOn L)) (h : CanTranslate N timeCoordinate t K L)
    (e : translations.translationRelation.conjugateTranslates conjugation t p.arrow q.arrow) :
    (germFunctor).map p ≫ conjugation.germBar.map (translations.translateGerm h) = (germFunctor).map q := by
  obtain ⟨Z,a,u,v,hs,hp,hq⟩ := e
  let T := onSet Z ((a.hom.base ≫ eqToHom (conjugation.base Z)).toFun '' X.carrier)
  let m : X ⟶ conjugation.barGermRep.obj T := ⟨a.hom,fun x hx => ⟨x,hx,rfl⟩⟩
  let b : T ⟶ germOn K := ⟨u,valid_original conjugation a u p hp⟩
  let w : T ⟶ germOn L := ⟨v,valid_original conjugation a v q hq⟩
  have e₁ : p = m ≫ conjugation.barGermRep.map b := hom_ext hp
  have e₂ : q = m ≫ conjugation.barGermRep.map w := hom_ext hq
  have he := congrArg conjugation.germBar.map (translations.map_translateGerm b w h hs)
  rw [Functor.map_comp,conjugation.germBar_map,conjugation.germBar_map] at he
  rw [e₁,e₂,Functor.map_comp,Functor.map_comp]
  erw [Category.assoc,he]
  rfl

end LocalTimeTranslations
end Wormholes.Source.SmoothStack
