module

public import Wormholes.SourceGermFrontier

/-!
# The arrow of time on a boundary component disjoint from the gluing

Away from the second image, an injective representative of the first
leg reflects membership in the glued region. Compactness makes the
second image closed. Every boundary identification disjoint from it thus retains the
same side condition on a neighborhood of each boundary point.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Filter Set
open scoped Topology

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {S X Y T W : sources.GermRep}

local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

theorem mem_iff_of_avoids {i : germOf X ⟶ germOf T} {j : germOf Y ⟶ germOf T}
    (hc : ∀ t : T.carrier, (∃ x, point i x = t) ∨ (∃ y, point j y = t))
    (s : W ⟶ X) (hs : shrink sources s) (g : W ⟶ T)
    (hg : Function.Injective g.arrow.base.toFun) (e : (germFunctor).map s ≫ i = (germFunctor).map g)
    (z : W.ambient.base.space) (hn : g.arrow.base z ∉ spatialImage j) :
    g.arrow.base z ∈ T.carrier ↔ s.arrow.base z ∈ X.carrier := by
  refine ⟨fun ht => ?_, fun hx => g.valid (mem_of_shrink s hs hx)⟩
  rcases hc ⟨g.arrow.base z,ht⟩ with ⟨x,he⟩ | ⟨y,he⟩
  · obtain ⟨w,hw,ew⟩ := hs.2 x.property
    have sw : (⟨s.arrow.base w,s.valid hw⟩ : X.carrier) = x := Subtype.ext ew
    have gw : g.arrow.base w = g.arrow.base z := congrArg Subtype.val
      ((point_of_rep i s g e ⟨w,hw⟩).symm.trans ((congrArg (point i) sw).trans he))
    exact s.valid (hg gw ▸ hw)
  · exact (hn ⟨y,congrArg Subtype.val he⟩).elim

theorem OmitsSide.post {a : germOf S ⟶ germOf X} {i : germOf X ⟶ germOf T} {j : germOf Y ⟶ germOf T}
    {side : Set S.ambient.base.space} (h : OmitsSide a side)
    (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier)
    (hi : Function.Injective (point i))
    (hc : ∀ t : T.carrier, (∃ x, point i x = t) ∨ (∃ y, point j y = t))
    (hd : Disjoint (spatialImage (a ≫ i)) (spatialImage j)) :
    OmitsSide (a ≫ i) side := by
  obtain ⟨W,s,hs,g,hg,ei⟩ := embedding_representative hx i hi
  obtain ⟨D,r,hr,p,ea⟩ := representative a
  obtain ⟨U,u,hu,v,ev⟩ := pull_shrink p s hs
  have hru := (shrink sources).comp_mem _ _ hu hr
  have ha : (germFunctor).map (u ≫ r) ≫ a = (germFunctor).map (v ≫ s) := by
    rw [Functor.map_comp, Category.assoc, ea, ← Functor.map_comp, ev]
  have he : (germFunctor).map (u ≫ r) ≫ a ≫ i = (germFunctor).map (v ≫ g) := by
    rw [← Category.assoc, ha, Functor.map_comp, Category.assoc, ei, Functor.map_comp]
  apply OmitsSide.of_eventually (u ≫ r) hru (v ≫ g) he
  intro z hz
  have hn : (v ≫ g).arrow.base z ∉ spatialImage j :=
    disjoint_left.mp hd ⟨_,congrArg Subtype.val (point_of_rep (a ≫ i) _ _ he ⟨z,hz⟩)⟩
  filter_upwards [h.on_rep (u ≫ r) hru (v ≫ s) ha z hz,
    ((v ≫ g).arrow.base.continuous.tendsto z).eventually
      ((spatialImage_compact hy j).isClosed.isOpen_compl.eventually_mem hn)] with w hw havoid
  exact (mem_iff_of_avoids hc s hs g hg ei (v.arrow.base w) havoid).trans hw

end Wormholes.Source.SmoothStack.GermRep
