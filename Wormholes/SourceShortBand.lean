module

public import Wormholes.SourceShortEnds

/-!
# Backward collar and its canonical comparison to a positive interval

Both the outgoing identification at time zero and the incoming
identification at time minus t are maps of germs of spacetime.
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
local notation "germOf" => Functor.obj (germs sources)


variable {translations}

theorem Short.band_in (h : translations.Short t) : translations.zeroSlice.carrier ⊆ (translations.band
    t).carrier := by
  intro x hx
  change (timeCoordinate.coord x).1 ∈ Icc (-t) 0
  rw [show (timeCoordinate.coord x).1 = 0 from hx]
  exact right_mem_Icc.mpr (neg_nonpos.mpr h.pos.le)

theorem Short.face_in (h : translations.Short t) : (translations.face t).carrier ⊆ (translations.band
    t).carrier := by
  intro x hx
  change (timeCoordinate.coord x).1 ∈ Icc (-t) 0
  rw [show (timeCoordinate.coord x).1 = -t from hx]
  exact left_mem_Icc.mpr (neg_nonpos.mpr h.pos.le)

theorem Short.to_face (h : translations.Short t) :
    CanTranslate N timeCoordinate (-t) translations.zeroSlice.carrier (translations.face t).carrier := by
  apply h.canTranslate (D := {0}) (F := {-t})
  · exact singleton_subset_iff.mpr (left_mem_Icc.mpr ((neg_nonpos.mpr h.pos.le).trans h.pos.le))
  rintro _ rfl
  exact add_zero _

theorem Short.from_face (h : translations.Short t) :
    CanTranslate N timeCoordinate t (translations.face t).carrier translations.zeroSlice.carrier := by
  apply h.canTranslate (D := {-t}) (F := {0})
  · exact singleton_subset_iff.mpr ⟨neg_nonpos.mpr h.pos.le,h.pos.le⟩
  rintro _ rfl
  exact add_neg_cancel _

theorem Short.to_past (h : translations.Short t) :
    CanTranslate N timeCoordinate (-t) translations.zeroSlice.carrier (translations.band t).carrier := by
  intro x hx
  obtain ⟨y,hy,he⟩ := h.to_face x hx
  exact ⟨y,h.face_in hy,he⟩

theorem Short.past (h : translations.Short t) :
    CanTranslate N timeCoordinate (-t) (translations.cylinderRegion t).carrier (translations.band
      t).carrier := by
  apply h.canTranslate (D := Icc 0 t) (F := Icc (-t) 0) (Icc_subset_Icc le_rfl h.pos.le)
  exact fun _ hx => ⟨le_add_of_nonneg_right hx.1,(add_le_add_right hx.2 (-t)).trans_eq
    (neg_add_cancel _)⟩

theorem Short.future (h : translations.Short t) :
    CanTranslate N timeCoordinate t (translations.band t).carrier (translations.cylinderRegion t).carrier := by
  apply h.canTranslate (D := Icc (-t) 0) (F := Icc 0 t)
    (Icc_subset_Icc (neg_nonpos.mpr h.pos.le) le_rfl)
  exact fun _ hx => ⟨(add_neg_cancel t).symm.trans_le (add_le_add_right hx.1 t),
    add_le_of_nonpos_right hx.2⟩

variable [Nonempty N.base.space] [T2Space SpatialFactor] [SecondCountableTopology SpatialFactor]

def bandIso (h : translations.Short t) : germOf (translations.band t) ≅ germOf (translations.cylinderRegion t) :=
  translations.translateGermIso h.future h.past

def faceIso (h : translations.Short t) : germOf (translations.face t) ≅ germOf translations.zeroSlice :=
  translations.translateGermIso h.from_face h.to_face

theorem start_band (h : translations.Short t) : start h ≫ (bandIso h).inv =
    translations.translateGerm h.to_past :=
  translations.sub_translateGerm h.zeroSlice_in h.past h.to_past

theorem finish_band (h : translations.Short t) : finish h ≫ (bandIso h).inv = sub N h.band_in := by
  change translations.translateGerm h.to_end ≫ translations.translateGerm h.past = _
  rw [translations.translateGerm_add _ _ (CanTranslate.zero h.band_in)
    (add_neg_cancel _),translations.translateGerm_zero]

theorem band_finish (h : translations.Short t) : sub N h.band_in ≫ (bandIso h).hom = finish h :=
  translations.sub_translateGerm h.band_in h.future h.to_end

theorem band_start (h : translations.Short t) : translations.translateGerm h.to_past ≫ (bandIso h).hom =
    start h := by
  rw [← start_band h,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem face_in_band (h : translations.Short t) :
    (faceIso h).inv ≫ sub N h.face_in = translations.translateGerm h.to_past :=
  translations.translateGerm_sub h.to_face h.face_in h.to_past

end LocalTimeTranslations
end Wormholes.Source.SmoothStack
