module

public import Wormholes.SourceWindowShift
public import Wormholes.SourceShortBand

/-!
# Endpoints of a short cylinder under t ↦ t and t ↦ −t

Reflection in the slice at time zero sends [0,β] to [−β,0].
Translation by β then interchanges the two ends. The lemmas
include the identifications of 𝓧-structures.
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
local notation "germOf" => Functor.obj (germs sources)


namespace Window
variable {e : (germs sources).obj translations.zeroSlice ≅ conjugation.germBar.obj ((germs sources).obj
  translations'.zeroSlice)}
  (W : Window translations translations' conjugation σ e)
variable {D D' : Set ℝ} {t : ℝ}


theorem at_time (h : W.Covers D) (g : BijOn σ D D') (hi : Function.Injective σ)
    (ht : t ∈ D) {s : ℝ} (he : σ t = s)
    (p : CanTranslate N timeCoordinate t translations.zeroSlice.carrier (translations.sectionAt D).carrier)
    (q : CanTranslate N' c' s translations'.zeroSlice.carrier (translations'.sectionAt D').carrier) :
    translations.translateGerm p ≫ (W.iso h g hi).hom = e.hom ≫ conjugation.germBar.map
      (translations'.translateGerm q) := by
  subst s
  exact W.intertwines h g hi ht p q

theorem at_zero (h : W.Covers D) (g : BijOn σ D D') (hi : Function.Injective σ)
    (ht : 0 ∈ D) (p : translations.zeroSlice.carrier ⊆ (translations.sectionAt D).carrier)
    (q : translations'.zeroSlice.carrier ⊆ (translations'.sectionAt D').carrier) :
    sub N p ≫ (W.iso h g hi).hom = e.hom ≫ conjugation.germBar.map (sub N' q) := by
  rw [← translations.translateGerm_zero p,← translations'.translateGerm_zero q]
  exact W.at_time h g hi ht (map_zero _) _ _

theorem same_ends (V : Window translations translations' conjugation (AddMonoidHom.id ℝ) e)
    (a : V.Covers (Icc 0 t)) (h : translations.Short t) (k : translations'.Short t) :
    ∃ j : germOf (translations.cylinderRegion t) ≅ conjugation.germBar.obj (germOf
      (translations'.cylinderRegion t)),
      start h ≫ j.hom = e.hom ≫ conjugation.germBar.map (start k) ∧
      finish h ≫ j.hom = e.hom ≫ conjugation.germBar.map (finish k) := by
  have g : BijOn (AddMonoidHom.id ℝ) (Icc 0 t) (Icc 0 t) := bijOn_id _
  have hi : Function.Injective (AddMonoidHom.id ℝ) := Function.injective_id
  exact ⟨V.iso a g hi,
    V.at_zero a g hi (left_mem_Icc.mpr h.pos.le) h.zeroSlice_in k.zeroSlice_in,
    V.intertwines a g hi (right_mem_Icc.mpr h.pos.le) h.to_end k.to_end⟩

theorem opposite_ends (V : Window translations translations' conjugation (-(AddMonoidHom.id ℝ)) e)
    (a : V.Covers (Icc 0 t)) (h : translations.Short t) (k : translations'.Short t) :
    ∃ j : germOf (translations.cylinderRegion t) ≅ conjugation.germBar.obj (germOf
      (translations'.cylinderRegion t)),
      start h ≫ j.hom = e.hom ≫ conjugation.germBar.map (finish k) ∧
      finish h ≫ j.hom = e.hom ≫ conjugation.germBar.map (start k) := by
  have hi : Function.Injective (-(AddMonoidHom.id ℝ)) := neg_injective
  have g : BijOn (-(AddMonoidHom.id ℝ)) (Icc 0 t) (Icc (-t) 0) := by
    refine ⟨fun x hx => ⟨neg_le_neg hx.2,neg_nonpos.mpr hx.1⟩,hi.injOn,?_⟩
    intro y hy
    exact ⟨-y,⟨neg_nonneg.mpr hy.2,neg_le.mp hy.1⟩,neg_neg _⟩
  have hs := V.at_zero a g hi (left_mem_Icc.mpr h.pos.le) h.zeroSlice_in k.band_in
  have hf := V.at_time (s := -t) a g hi (right_mem_Icc.mpr h.pos.le) rfl h.to_end k.to_past
  refine ⟨V.iso a g hi ≪≫ conjugation.germBar.mapIso (bandIso k),?_,?_⟩
  · change sub N h.zeroSlice_in ≫ (V.iso a g hi).hom ≫ conjugation.germBar.map (bandIso k).hom = _
    rw [← Category.assoc,hs,Category.assoc,← conjugation.germBar.map_comp,band_finish]
  · change translations.translateGerm h.to_end ≫ (V.iso a g hi).hom ≫ conjugation.germBar.map (bandIso k).hom = _
    rw [← Category.assoc,hf,Category.assoc,← conjugation.germBar.map_comp,band_start]

end Window
end LocalTimeTranslations
end Wormholes.Source.SmoothStack
