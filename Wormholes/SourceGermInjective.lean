module

public import Wormholes.SourceGermPoints
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Injective and invertible germs of spacetime

A local diffeomorphism injective on a compact subset remains injective
on some open neighborhood. We can therefore represent a germ injective
on points of the subset by an open embedding. When the point map is also
surjective both arrows in that representation are shrinkings.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory TopologicalSpace Topology Set
open scoped Topology

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {X Y T : sources.GermRep}

theorem compact_of_shrink (s : T ⟶ X) (hs : shrink sources s) (hX : IsCompact X.carrier) :
    IsCompact T.carrier := by
  have he : IsOpenEmbedding s.arrow.base.toFun :=
    .of_continuous_injective_isOpenMap s.arrow.base.continuous hs.1 s.arrow.base.etale.isOpenMap
  have e : s.arrow.base.toFun '' T.carrier = X.carrier := Subset.antisymm s.valid.image_subset hs.2
  rwa [he.isEmbedding.isCompact_iff, e]

theorem injective_open (hX : IsCompact X.carrier) (f : X ⟶ Y)
    (hf : InjOn f.arrow.base.toFun X.carrier) :
    ∃ U : Opens X.ambient.base.space, X.carrier ⊆ U ∧ InjOn f.arrow.base.toFun U := by
  have loc : ∀ x ∈ X.carrier, ∃ V ∈ 𝓝 x, InjOn f.arrow.base.toFun V := by
    intro x _
    have h := f.arrow.base.etale x
    exact ⟨h.localInverse.target,h.localInverse.open_target.mem_nhds h.localInverse_mem_target,
      (show LeftInvOn h.localInverse f.arrow.base.toFun h.localInverse.target from
        fun _ hz => h.localInverse_left_inv hz).injOn⟩
  obtain ⟨U,ho,hs,hi⟩ := hf.exists_isOpen_superset hX
    (fun _ _ => f.arrow.base.continuous.continuousAt) loc
  exact ⟨⟨U,ho⟩,hs,hi⟩

theorem embedding_representative (hX : IsCompact X.carrier)
    (f : (germs sources).obj X ⟶ (germs sources).obj Y) (hf : Function.Injective (point f)) :
    ∃ (T : sources.GermRep) (s : T ⟶ X) (_ : shrink sources s) (g : T ⟶ Y),
      Function.Injective g.arrow.base.toFun ∧ (germs sources).map s ≫ f = (germs sources).map g := by
  obtain ⟨T,s,hs,g,e⟩ := representative f
  have hi : InjOn g.arrow.base.toFun T.carrier := by
    intro x hx y hy hxy
    have he := (point_of_rep f s g e ⟨x,hx⟩).trans
      ((Subtype.ext hxy).trans (point_of_rep f s g e ⟨y,hy⟩).symm)
    exact hs.1 (congrArg Subtype.val (hf he))
  obtain ⟨U,hu,hg⟩ := injective_open (compact_of_shrink s hs hX) g hi
  refine ⟨T.patch U,T.incl U ≫ s,(shrink sources).comp_mem _ _ (T.incl_shrink U hu) hs,
    T.incl U ≫ g,?_,?_⟩
  · intro x y he
    exact Subtype.ext (hg x.property y.property he)
  · rw [Functor.map_comp, Category.assoc, e, Functor.map_comp]

theorem isIso_iff_bijective (hX : IsCompact X.carrier)
    (f : (germs sources).obj X ⟶ (germs sources).obj Y) :
    IsIso f ↔ Function.Bijective (point f) := by
  constructor
  · intro _
    exact (homeomorph (asIso f)).bijective
  · intro hf
    obtain ⟨T,s,hs,g,hg,e⟩ := embedding_representative hX f hf.1
    have h : shrink sources g := by
      refine ⟨hg,?_⟩
      intro y hy
      obtain ⟨x,hx⟩ := hf.2 ⟨y,hy⟩
      obtain ⟨t,ht,et⟩ := hs.2 x.property
      have eq : (⟨s.arrow.base t,s.valid ht⟩ : X.carrier) = x := Subtype.ext et
      have he := point_of_rep f s g e ⟨t,ht⟩
      exact ⟨t,ht,congrArg Subtype.val (he.symm.trans ((congrArg (point f) eq).trans hx))⟩
    let := shrink_iso s hs
    let := shrink_iso g h
    rw [(IsIso.eq_inv_comp _).mpr e]
    infer_instance

end Wormholes.Source.SmoothStack.GermRep
