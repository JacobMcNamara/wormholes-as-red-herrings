module

public import Wormholes.SourceGermTimeTranslations
public import Wormholes.SourceGermSplit
public import Wormholes.GermCollarWidth
public import Wormholes.GermCylinderRegion

/-!
# Short cylinders inside a single time chart

A parameter t is short if t > 0 and the chart contains [−t,t] × B.
Compactness of B gives a uniform interval of such parameters. We use
[0,t] × B for the cylinder and [−t,0] × B for its reflection.

`zeroSlice` denotes {0} × B in the chart. The two maps `start`
and `finish` from its germ to the cylinder are inclusion and the
given translation by t. The latter carries the identification of
𝓧-structures.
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


/-- A two-sided interval contained in the chart. -/
structure Short (_d : LocalTimeTranslations (sources := sources) N timeCoordinate) (t : ℝ) : Prop where
  pos : 0 < t
  cover : ∀ z : ℝ × SpatialFactor, z.1 ∈ Icc (-t) t → z ∈ range timeCoordinate.coord

theorem short_exists [CompactSpace SpatialFactor] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε → translations.Short t := by
  obtain ⟨ε,hε,h⟩ := uniform_strip (p := fun z => z ∈ range timeCoordinate.coord)
    (fun x => timeCoordinate.embedding.isOpen_range.mem_nhds (timeCoordinate.cover (show (0,x) ∈ Cylinder.zero
      SpatialFactor from rfl)))
  refine ⟨ε,hε,fun t ht he => ⟨ht,fun z hz => ?_⟩⟩
  exact h z.1 ⟨(neg_lt_neg he).trans_le hz.1,hz.2.trans_lt he⟩ z.2

theorem Short.mono {translations : LocalTimeTranslations (sources := sources) N timeCoordinate}
    (h : translations.Short t) (hs : 0 < s) (e : s ≤ t) :
    translations.Short s := ⟨hs,fun z hz => h.cover z (Icc_subset_Icc (neg_le_neg e) e hz)⟩

abbrev sectionAt (_d : LocalTimeTranslations (sources := sources) N timeCoordinate) (D : Set ℝ) :=
  onSet N {x | (timeCoordinate.coord x).1 ∈ D}

abbrev zeroSlice := translations.sectionAt {0}
abbrev cylinderRegion (t : ℝ) := translations.sectionAt (Icc 0 t)
abbrev band (t : ℝ) := translations.sectionAt (Icc (-t) 0)
abbrev face (t : ℝ) := translations.sectionAt {-t}

theorem compact_section [CompactSpace SpatialFactor] {D : Set ℝ} (h : IsCompact D)
    (k : ∀ z : ℝ × SpatialFactor, z.1 ∈ D → z ∈ range timeCoordinate.coord) :
    IsCompact (translations.sectionAt D).carrier := by
  have eq : timeCoordinate.coord '' (translations.sectionAt D).carrier = D ×ˢ univ := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,mem_univ _⟩
    · intro hz
      obtain ⟨x,rfl⟩ := k z hz.1
      exact ⟨x,hz.1,rfl⟩
  rw [timeCoordinate.embedding.isEmbedding.isCompact_iff,eq]
  exact h.prod isCompact_univ

theorem zeroSlice_compact [CompactSpace SpatialFactor] : IsCompact translations.zeroSlice.carrier :=
  translations.compact_section (D := {0}) isCompact_singleton (fun _ hz => timeCoordinate.cover hz)

variable {translations}

theorem Short.cylinderRegion_compact [CompactSpace SpatialFactor] (h : translations.Short t) :
    IsCompact (translations.cylinderRegion t).carrier :=
  translations.compact_section (D := Icc 0 t) isCompact_Icc
    (fun z hz => h.cover z ⟨(neg_nonpos.mpr h.pos.le).trans hz.1,hz.2⟩)

theorem Short.band_compact [CompactSpace SpatialFactor] (h : translations.Short t) :
    IsCompact (translations.band t).carrier :=
  translations.compact_section (D := Icc (-t) 0) isCompact_Icc
    (fun z hz => h.cover z ⟨hz.1,hz.2.trans h.pos.le⟩)

theorem Short.canTranslate {D F : Set ℝ} (h : translations.Short t)
    (he : F ⊆ Icc (-t) t) (m : ∀ u ∈ D, s + u ∈ F) :
    CanTranslate N timeCoordinate s (translations.sectionAt D).carrier (translations.sectionAt F).carrier := by
  intro x hx
  have hu : (timeCoordinate.translate s x).1 ∈ F := m _ hx
  obtain ⟨y,e⟩ := h.cover _ (he hu)
  refine ⟨y,?_,e⟩
  change (timeCoordinate.coord y).1 ∈ F
  rw [e]
  exact hu

theorem Short.zeroSlice_in (h : translations.Short t) : translations.zeroSlice.carrier ⊆
    (translations.cylinderRegion t).carrier := by
  intro x hx
  change (timeCoordinate.coord x).1 ∈ Icc 0 t
  rw [show (timeCoordinate.coord x).1 = 0 from hx]
  exact left_mem_Icc.mpr h.pos.le

theorem Short.to_end (h : translations.Short t) :
    CanTranslate N timeCoordinate t translations.zeroSlice.carrier (translations.cylinderRegion t).carrier := by
  apply h.canTranslate (D := {0}) (F := Icc 0 t) (Icc_subset_Icc (neg_nonpos.mpr h.pos.le) le_rfl)
  rintro _ rfl
  rw [add_zero]
  exact right_mem_Icc.mpr h.pos.le

def start (h : translations.Short t) : germOf translations.zeroSlice ⟶ germOf (translations.cylinderRegion
    t) := sub N h.zeroSlice_in
def finish (h : translations.Short t) : germOf translations.zeroSlice ⟶ germOf (translations.cylinderRegion
    t) := translations.translateGerm h.to_end

theorem start_coord (h : translations.Short t) (x : translations.zeroSlice.carrier) :
    timeCoordinate.coord (point (start h) x).val = timeCoordinate.coord x.val := by
  rw [start,point_sub]

theorem finish_coord (h : translations.Short t) (x : translations.zeroSlice.carrier) :
    timeCoordinate.coord (point (finish h) x).val = (t,(timeCoordinate.coord x.val).2) := by
  rw [finish,translations.translateGerm_coord,Spacetime.TimeCoordinate.translate,show (timeCoordinate.coord
    x.val).1 = 0 from x.property,
    add_zero]

theorem start_inj (h : translations.Short t) : Function.Injective (point (start h)) := by
  intro x y e
  apply Subtype.ext
  apply timeCoordinate.embedding.injective
  rw [← start_coord h x,← start_coord h y,e]

theorem finish_inj (h : translations.Short t) : Function.Injective (point (finish h)) :=
  translations.translateGerm_inj h.to_end

end LocalTimeTranslations
end Wormholes.Source.SmoothStack
