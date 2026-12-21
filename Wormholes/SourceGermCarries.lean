module

public import Wormholes.SourceGermSide

/-!
# Transport of a side by a map of germs of spacetime

The side condition concerns ambient neighborhoods of the subset.
It is preserved by composition and reflected by postcomposition
with a map carrying the corresponding side. In particular the
inverse of a side-preserving isomorphism preserves the same side.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory TopologicalSpace Wormholes.Spatial.Germ Filter
open scoped Topology

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
  {D S X Y : sources.GermRep}

local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

/-- The inverse image of the corresponding side in the target is the corresponding side in the domain near the subset. -/
def CarriesSide (f : germOf S ⟶ germOf X) (s : Set S.ambient.base.space)
    (t : Set X.ambient.base.space) : Prop :=
  ∃ (D : sources.GermRep) (r : D ⟶ S) (_ : shrink sources r) (p : D ⟶ X),
    (germFunctor).map r ≫ f = (germFunctor).map p ∧
    ∀ z, p.arrow.base z ∈ t ↔ r.arrow.base z ∈ s

variable {f : (germs sources).obj S ⟶ (germs sources).obj X} {g : (germs sources).obj X ⟶ (germs sources).obj Y}
  {s : Set S.ambient.base.space} {t : Set X.ambient.base.space} {u : Set Y.ambient.base.space}

theorem CarriesSide.id (s : Set S.ambient.base.space) : CarriesSide (𝟙 (germOf S)) s s :=
  ⟨S,𝟙 S,(shrink sources).id_mem S,𝟙 S,Category.comp_id _,fun _ => Iff.rfl⟩

theorem CarriesSide.of_eventually (r : D ⟶ S) (hr : shrink sources r) (p : D ⟶ X)
    (e : (germFunctor).map r ≫ f = (germFunctor).map p)
    (h : ∀ z ∈ D.carrier, ∀ᶠ w in 𝓝 z, p.arrow.base w ∈ t ↔ r.arrow.base w ∈ s) :
    CarriesSide f s t := by
  let U : Opens D.ambient.base.space :=
    ⟨interior {w | p.arrow.base w ∈ t ↔ r.arrow.base w ∈ s},isOpen_interior⟩
  have hu : D.carrier ⊆ U := fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx)
  exact ⟨D.patch U,D.incl U ≫ r,(shrink sources).comp_mem _ _ (D.incl_shrink U hu) hr,
    D.incl U ≫ p,by rw [Functor.map_comp,Category.assoc,e,Functor.map_comp],
    fun z => interior_subset z.property⟩

theorem CarriesSide.on_rep (h : CarriesSide f s t)
    (r : D ⟶ S) (_hr : shrink sources r) (p : D ⟶ X) (e : (germFunctor).map r ≫ f = (germFunctor).map p)
    (z : D.ambient.base.space) (hz : z ∈ D.carrier) :
    ∀ᶠ w in 𝓝 z, p.arrow.base w ∈ t ↔ r.arrow.base w ∈ s := by
  obtain ⟨R,a,ha,b,hb,ho⟩ := h
  obtain ⟨U,l,hl,k,hk⟩ := pull_shrink r a ha
  have he : (germFunctor).map (l ≫ p) = (germFunctor).map (k ≫ b) := by
    rw [Functor.map_comp,← e,← Category.assoc,← Functor.map_comp,hk,
      Functor.map_comp,Category.assoc,hb,Functor.map_comp]
  obtain ⟨T,c,hc,eq⟩ := (map_eq_iff _ _).mp he
  obtain ⟨x,_,hx⟩ := ((shrink sources).comp_mem _ _ hc hl).2 hz
  filter_upwards [(Spacetime.open_range (c ≫ l).arrow.base).mem_nhds
    (show z ∈ Set.range (c ≫ l).arrow.base.toFun from ⟨x,hx⟩)] with w hw
  obtain ⟨y,rfl⟩ := hw
  change (c ≫ l ≫ p).arrow.base y ∈ t ↔ (c ≫ l ≫ r).arrow.base y ∈ s
  rw [eq,hk]
  exact ho _

private theorem compose_rep {R : sources.GermRep}
    {r : D ⟶ S} {p : D ⟶ X} {a : R ⟶ X} {b : R ⟶ Y}
    (e : (germFunctor).map r ≫ f = (germFunctor).map p) (d : (germFunctor).map a ≫ g = (germFunctor).map b)
    {T : sources.GermRep} (l : T ⟶ D) (k : T ⟶ R) (h : l ≫ p = k ≫ a) :
    (germFunctor).map (l ≫ r) ≫ f ≫ g = (germFunctor).map (k ≫ b) := by
  rw [Functor.map_comp,Category.assoc,← Category.assoc _ f,e,← Category.assoc,
    ← Functor.map_comp,h,Functor.map_comp,Category.assoc,d,Functor.map_comp]

theorem CarriesSide.comp (hf : CarriesSide f s t) (hg : CarriesSide g t u) :
    CarriesSide (f ≫ g) s u := by
  obtain ⟨D,r,hr,p,e,hp⟩ := hf
  obtain ⟨R,a,ha,b,d,hb⟩ := hg
  obtain ⟨T,l,hl,k,hk⟩ := pull_shrink p a ha
  refine ⟨T,l ≫ r,(shrink sources).comp_mem _ _ hl hr,k ≫ b,compose_rep e d l k hk,?_⟩
  intro z
  refine (hb (k.arrow.base z)).trans ?_
  change (k ≫ a).arrow.base z ∈ t ↔ _
  rw [← hk]
  exact hp _

theorem CarriesSide.cancel_right (hg : CarriesSide g t u)
    (h : CarriesSide (f ≫ g) s u) : CarriesSide f s t := by
  obtain ⟨D,r,hr,p,e⟩ := representative f
  obtain ⟨R,a,ha,b,d,hb⟩ := hg
  obtain ⟨T,l,hl,k,hk⟩ := pull_shrink p a ha
  have hs := (shrink sources).comp_mem _ _ hl hr
  apply CarriesSide.of_eventually (l ≫ r) hs (l ≫ p)
    (by rw [Functor.map_comp,Category.assoc,e,Functor.map_comp])
  intro z hz
  filter_upwards [h.on_rep (l ≫ r) hs (k ≫ b) (compose_rep e d l k hk) z hz] with w hw
  rw [hk]
  exact (hb (k.arrow.base w)).symm.trans hw

theorem CarriesSide.symm {i : germOf S ≅ germOf X} (h : CarriesSide i.hom s t) :
    CarriesSide i.inv t s := by
  apply h.cancel_right
  rw [i.inv_hom_id]
  exact CarriesSide.id t

theorem CarriesSide.compl (h : CarriesSide f s t) : CarriesSide f sᶜ tᶜ := by
  obtain ⟨D,r,hr,p,e,hp⟩ := h
  exact ⟨D,r,hr,p,e,fun z => not_congr (hp z)⟩

theorem OmitsSide.pre (hg : OmitsSide g t) (hf : CarriesSide f s t) :
    OmitsSide (f ≫ g) s :=
  hf.compl.comp (u := Y.carrier) hg

end Wormholes.Source.SmoothStack.GermRep
