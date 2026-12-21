module

public import Wormholes.SourceGermBarStep
public import Wormholes.SourceWindowIso

/-!
# Naturality of the interval comparison on translated slices

All equations concern morphisms in the total category of the source,
localized along the respective subsets.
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
  {translations : LocalTimeTranslations (sources := sources) N timeCoordinate}
variable {P' : Type u} [TopologicalSpace P'] {N' : sources.XManifold} {c' : N'.base.TimeCoordinate P'}
  {translations' : LocalTimeTranslations (sources := sources) N' c'}
  [Nonempty N.base.space] [T2Space SpatialFactor] [SecondCountableTopology SpatialFactor]
  [Nonempty N'.base.space] [T2Space P'] [SecondCountableTopology P']
  {conjugation : sources.Conjugation} {σ : ℝ →+ ℝ}
local notation "germFunctor" => germs sources


namespace Window
variable {e : (germs sources).obj translations.zeroSlice ≅ conjugation.germBar.obj ((germs sources).obj
  translations'.zeroSlice)}
  (W : Window translations translations' conjugation σ e)
variable {D D' : Set ℝ} {t : ℝ}


theorem to_sector (h : W.Covers D) (ht : t ∈ D) :
    ∃ (Y : sources.GermRep) (a : Y ⟶ W.representative) (b : Y ⟶ W.sector D),
      shrink sources a ∧ (translations.translationRelation.restrict W.restriction.arrow).Translates t a.arrow
        b.arrow := by
  let i := W.restriction.arrow.base ≫ timeCoordinate.incl translations.smooth
  have hi : Function.Injective i.toFun := timeCoordinate.embedding.injective.comp W.left.1
  let f := translations.translationRelation.restrict W.restriction.arrow
  let U := (timeCoordinate.chart translations.smooth).domain i t
  have hu : W.representative.carrier ⊆ U := by
    intro x hx
    change (t + (W.coord x).1,(W.coord x).2) ∈ range W.coord
    rw [(W.mem x).mp hx,add_zero]
    exact h _ ht
  let a := W.representative.incl U
  let m := f.translationLift hi t
  have he : f.Translates t a.arrow m := f.translationLift_translates hi t
  refine ⟨_,a,⟨m,?_⟩,W.representative.incl_shrink U hu,he⟩
  intro x hx
  have e : (t + (W.coord x.val).1,(W.coord x.val).2) = W.coord (m.base x) :=
    congrArg (fun q : (W.representative.patch U).ambient.base ⟶ timeCoordinate.total translations.smooth =>
      q x) (f.base he)
  change (W.coord (m.base x)).1 ∈ D
  rw [← e,(W.mem x.val).mp hx,add_zero]
  exact ht

theorem intertwines (h : W.Covers D) (g : BijOn σ D D') (hi : Function.Injective σ)
    (ht : t ∈ D) (p : CanTranslate N timeCoordinate t translations.zeroSlice.carrier (translations.sectionAt
      D).carrier)
    (q : CanTranslate N' c' (σ t) translations'.zeroSlice.carrier (translations'.sectionAt D').carrier) :
    translations.translateGerm p ≫ (W.iso h g hi).hom = e.hom ≫ conjugation.germBar.map
      (translations'.translateGerm q) := by
  obtain ⟨Y,a,b,ha,hb⟩ := W.to_sector h ht
  have hl := translations.map_translateGerm (a ≫ W.restriction) (b ≫ W.prior D) p hb
  have hr := translations'.map_bar_translateGerm conjugation (a ≫ W.toConjugate)
    (b ≫ W.after g) q (W.preserves hb)
  have _ := shrink_iso _ ((shrink sources).comp_mem _ _ ha W.left)
  apply (cancel_epi ((germFunctor).map (a ≫ W.restriction))).mp
  rw [← Category.assoc,hl,Functor.map_comp,Category.assoc]
  erw [W.prior_iso h g hi]
  have he : (germFunctor).map (a ≫ W.restriction) ≫ e.hom = (germFunctor).map (a ≫ W.toConjugate) := by
    rw [Functor.map_comp,Category.assoc,W.agrees,Functor.map_comp]
    rfl
  erw [← Category.assoc ((germFunctor).map (a ≫ W.restriction)),he,hr]
  exact ((germFunctor).map_comp _ _).symm

end Window
end LocalTimeTranslations
end Wormholes.Source.SmoothStack
