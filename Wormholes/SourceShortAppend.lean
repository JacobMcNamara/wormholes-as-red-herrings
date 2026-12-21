module

public import Wormholes.SourceShortEnds
public import Wormholes.SourceJoinedComparison

/-!
# Gluing two intervals in a single time chart

The identification at the intermediate slice is the equality of
germs of spacetime given by the partial action law. The images of the
two subintervals then determine the class of the glued cylinder by excision.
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


variable {translations} (h : translations.Short s) (k : translations.Short t) (m : translations.Short (s+t))

theorem Short.cylinderRegion_in (k : translations.Short t) :
    (translations.cylinderRegion s).carrier ⊆ (translations.cylinderRegion (s+t)).carrier :=
  fun _ hx => Icc_subset_Icc le_rfl (le_add_of_nonneg_right k.pos.le) hx

theorem Short.adjacent (m : translations.Short (s+t)) (h : translations.Short s) :
    CanTranslate N timeCoordinate s (translations.cylinderRegion t).carrier (translations.cylinderRegion
      (s+t)).carrier := by
  apply m.canTranslate (D := Icc 0 t) (F := Icc 0 (s+t))
    (Icc_subset_Icc (neg_nonpos.mpr m.pos.le) le_rfl)
  exact fun _ hx => ⟨add_nonneg h.pos.le hx.1,add_le_add_right hx.2 s⟩

def firstPart (k : translations.Short t) : germOf (translations.cylinderRegion s) ⟶
    germOf (translations.cylinderRegion (s+t)) := sub N k.cylinderRegion_in

def secondPart (h : translations.Short s) (m : translations.Short (s+t)) : germOf (translations.cylinderRegion
    t) ⟶ germOf (translations.cylinderRegion (s+t)) :=
  translations.translateGerm (m.adjacent h)

theorem start_first : start h ≫ firstPart k = start m := sub_comp _ _

variable [Nonempty N.base.space] [T2Space SpatialFactor] [SecondCountableTopology SpatialFactor]

theorem finish_second : finish k ≫ secondPart h m = finish m :=
  translations.translateGerm_add k.to_end (m.adjacent h) m.to_end (add_comm t s)

theorem commonBoundary : finish h ≫ firstPart k = start k ≫ secondPart h m := by
  have e : CanTranslate N timeCoordinate s translations.zeroSlice.carrier (translations.cylinderRegion
    (s+t)).carrier :=
    fun x hx => by
      obtain ⟨y,hy,he⟩ := h.to_end x hx
      exact ⟨y,k.cylinderRegion_in hy,he⟩
  exact (translations.translateGerm_sub h.to_end k.cylinderRegion_in e).trans (translations.sub_translateGerm
    k.zeroSlice_in (m.adjacent h) e).symm

theorem adjacent_gluedRegions [CompactSpace SpatialFactor] :
    GluedRegions (finish h) (start k) (firstPart k) (secondPart h m) := by
  apply GluedRegions.of_points (commonBoundary h k m) translations.zeroSlice_compact h.cylinderRegion_compact
    k.cylinderRegion_compact (finish_inj h) (sub_injective _) (translations.translateGerm_inj _)
  · intro x
    have hx : (timeCoordinate.coord x.val).1 ∈ Icc 0 (s+t) := x.property
    rcases le_total (timeCoordinate.coord x.val).1 s with hl|hr
    · exact Or.inl ⟨⟨x.val,hx.1,hl⟩,Subtype.ext (point_sub _ _)⟩
    · right
      let z := ((timeCoordinate.coord x.val).1 - s,(timeCoordinate.coord x.val).2)
      have hz : z.1 ∈ Icc 0 t :=
        ⟨sub_nonneg.mpr hr,sub_le_iff_le_add.mpr (hx.2.trans_eq (add_comm s t))⟩
      obtain ⟨y,hy⟩ := k.cover z ⟨(neg_nonpos.mpr k.pos.le).trans hz.1,hz.2⟩
      let w : (translations.cylinderRegion t).carrier := ⟨y,by
        change (timeCoordinate.coord y).1 ∈ Icc 0 t
        rw [hy]
        exact hz⟩
      refine ⟨w,Subtype.ext (timeCoordinate.embedding.injective ?_)⟩
      rw [secondPart,translations.translateGerm_coord,Spacetime.TimeCoordinate.translate,
        show timeCoordinate.coord w.val = z from hy]
      simp [z]
  · intro x y e
    have ex : timeCoordinate.coord x.val = timeCoordinate.translate s y.val := by
      rw [← translations.translateGerm_coord (m.adjacent h) y,← show point (firstPart k) x =
        point (translations.translateGerm (m.adjacent h)) y from e,firstPart,point_sub]
    have hx : (timeCoordinate.coord x.val).1 ≤ s := (show (timeCoordinate.coord x.val).1 ∈ Icc 0
      s from x.property).2
    have hy : 0 ≤ (timeCoordinate.coord y.val).1 := (show (timeCoordinate.coord y.val).1 ∈ Icc 0
      t from y.property).1
    rw [ex,Spacetime.TimeCoordinate.translate] at hx
    have he : (timeCoordinate.coord y.val).1 = 0 := le_antisymm (by simpa using hx) hy
    let z : translations.zeroSlice.carrier := ⟨y.val,he⟩
    refine ⟨z,Subtype.ext (timeCoordinate.embedding.injective ?_),Subtype.ext (point_sub _ _)⟩
    rw [finish_coord,ex,Spacetime.TimeCoordinate.translate,he,add_zero]

end LocalTimeTranslations
end Wormholes.Source.SmoothStack
