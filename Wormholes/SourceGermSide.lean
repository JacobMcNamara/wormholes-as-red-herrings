module

public import Wormholes.SourceGermComplementarySides
public import Wormholes.GermSides

/-!
# The arrow of time at an incoming or outgoing boundary

At an outgoing boundary the region lies on the past side, and at
an incoming boundary on the future side. A representative of the map
of germs tests this condition near the subset. Agreement on a
smaller neighborhood makes the test independent of the representative.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)
open Filter
open scoped Topology
variable {D : sources.GermRep}

/-- A boundary identification omits precisely the indicated side, locally along the subset. -/
def OmitsSide (f : germOf S ⟶ germOf X) (side : Set S.ambient.base.space) : Prop :=
  ∃ (D : sources.GermRep) (r : D ⟶ S) (_ : shrink sources r) (p : D ⟶ X),
    (germFunctor).map r ≫ f = (germFunctor).map p ∧
    ∀ z, p.arrow.base z ∈ X.carrier ↔ r.arrow.base z ∉ side

variable {side : Set S.ambient.base.space}

theorem OmitsSide.of_eventually {f : germOf S ⟶ germOf X}
    (s : D ⟶ S) (hs : shrink sources s) (p : D ⟶ X) (e : (germFunctor).map s ≫ f = (germFunctor).map p)
    (h : ∀ z ∈ D.carrier, ∀ᶠ w in 𝓝 z, p.arrow.base w ∈ X.carrier ↔ s.arrow.base w ∉ side) :
    OmitsSide f side := by
  let U : Opens D.ambient.base.space :=
    ⟨interior {w | p.arrow.base w ∈ X.carrier ↔ s.arrow.base w ∉ side},isOpen_interior⟩
  have hu : D.carrier ⊆ U := fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx)
  exact ⟨D.patch U,D.incl U ≫ s,(shrink sources).comp_mem _ _ (D.incl_shrink U hu) hs,
    D.incl U ≫ p,by rw [Functor.map_comp,Category.assoc,e,Functor.map_comp],
    fun z => interior_subset z.property⟩

theorem OmitsSide.on_rep {f : germOf S ⟶ germOf X} (h : OmitsSide f side)
    (s : D ⟶ S) (_hs : shrink sources s) (p : D ⟶ X) (e : (germFunctor).map s ≫ f = (germFunctor).map p)
    (z : D.ambient.base.space) (hz : z ∈ D.carrier) :
    ∀ᶠ w in 𝓝 z, p.arrow.base w ∈ X.carrier ↔ s.arrow.base w ∉ side := by
  obtain ⟨R,r,hr,a,ha,ho⟩ := h
  obtain ⟨U,u,hu,v,hv⟩ := pull_shrink s r hr
  have he : (germFunctor).map (u ≫ p) = (germFunctor).map (v ≫ a) := by
    rw [Functor.map_comp,← e,← Category.assoc,← Functor.map_comp,hv,
      Functor.map_comp,Category.assoc,ha,Functor.map_comp]
  obtain ⟨T,t,ht,eq⟩ := (map_eq_iff _ _).mp he
  have hc := (shrink sources).comp_mem _ _ ht hu
  obtain ⟨x,_,hx⟩ := hc.2 hz
  filter_upwards [(Spacetime.open_range (t ≫ u).arrow.base).mem_nhds
    (show z ∈ Set.range (t ≫ u).arrow.base.toFun from ⟨x,hx⟩)] with w hw
  obtain ⟨y,rfl⟩ := hw
  change (t ≫ u ≫ p).arrow.base y ∈ X.carrier ↔ (t ≫ u ≫ s).arrow.base y ∉ side
  rw [eq,hv]
  exact ho _

theorem Fills.of_eventually {f : germOf S ⟶ germOf X} {g : germOf S ⟶ germOf Y}
    (s : D ⟶ S) (hs : shrink sources s) (p : D ⟶ X) (q : D ⟶ Y)
    (hp : (germFunctor).map s ≫ f = (germFunctor).map p) (hq : (germFunctor).map s ≫ g = (germFunctor).map q)
    (h : ∀ z ∈ D.carrier, ∀ᶠ w in 𝓝 z,
      p.arrow.base w ∈ X.carrier ∨ q.arrow.base w ∈ Y.carrier) : Fills f g := by
  let U : Opens D.ambient.base.space := ⟨_root_.interior {w |
    p.arrow.base w ∈ X.carrier ∨ q.arrow.base w ∈ Y.carrier},isOpen_interior⟩
  have hu : D.carrier ⊆ U := fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx)
  exact ⟨D.patch U,D.incl U ≫ s,(shrink sources).comp_mem _ _ (D.incl_shrink U hu) hs,
    D.incl U ≫ p,D.incl U ≫ q,by rw [Functor.map_comp,Category.assoc,hp,Functor.map_comp],
    by rw [Functor.map_comp,Category.assoc,hq,Functor.map_comp],fun z => interior_subset z.property⟩

theorem opposite_sides {f : germOf S ⟶ germOf X} {g : germOf S ⟶ germOf Y} (u : Sides S.carrier)
    (left : OmitsSide f u.future) (right : OmitsSide g u.past) :
    Meet f g ∧ Fills f g := by
  obtain ⟨D,s,hs,p,q,hp,hq⟩ := simultaneous_representative f g
  constructor
  · apply Meet.of_eventually s hs p q hp hq
    intro z hz
    filter_upwards [left.on_rep s hs p hp z hz, right.on_rep s hs q hq z hz,
      (s.arrow.base.continuous.tendsto z).eventually (u.local_sides _ (s.valid hz))]
      with w hl hr h
    exact fun x y => mem_of_shrink s hs (h.1.mpr ⟨hl.mp x,hr.mp y⟩)
  · apply Fills.of_eventually s hs p q hp hq
    intro z hz
    filter_upwards [left.on_rep s hs p hp z hz, right.on_rep s hs q hq z hz,
      (s.arrow.base.continuous.tendsto z).eventually (u.local_sides _ (s.valid hz))]
      with w hl hr h
    by_cases e : s.arrow.base w ∈ u.future
    · exact Or.inr (hr.mpr fun k => h.2 ⟨e,k⟩)
    · exact Or.inl (hl.mpr e)

end Wormholes.Source.SmoothStack.GermRep
