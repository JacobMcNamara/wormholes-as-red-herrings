module

public import Wormholes.SourceGermInjective

/-!
# A common neighborhood for two boundary identifications

Represent both maps of germs on one neighborhood of B. The condition
`Meet` says that the inverse images of the two regions intersect precisely
in B. For a compact B embedded in both regions we can make both
representatives injective while preserving this condition.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory TopologicalSpace Set
open scoped Topology

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {S X Y D T : sources.GermRep}
  {f : (germs sources).obj S ⟶ (germs sources).obj X} {g : (germs sources).obj S ⟶ (germs sources).obj Y}

def Meet (f : (germs sources).obj S ⟶ (germs sources).obj X) (g : (germs sources).obj S ⟶
    (germs sources).obj Y) :
    Prop :=
  ∃ (D : sources.GermRep) (s : D ⟶ S) (_ : shrink sources s) (p : D ⟶ X) (q : D ⟶ Y),
    (germs sources).map s ≫ f = (germs sources).map p ∧ (germs sources).map s ≫ g = (germs sources).map q ∧
      ∀ z, p.arrow.base z ∈ X.carrier → q.arrow.base z ∈ Y.carrier → z ∈ D.carrier

private theorem precompose_rep {s : D ⟶ S} {p : D ⟶ X}
    (h : (germs sources).map s ≫ f = (germs sources).map p) (r : T ⟶ D) :
    (germs sources).map (r ≫ s) ≫ f = (germs sources).map (r ≫ p) := by
  rw [Functor.map_comp,Category.assoc,h,Functor.map_comp]

theorem simultaneous_representative (f : (germs sources).obj S ⟶ (germs sources).obj X)
    (g : (germs sources).obj S ⟶ (germs sources).obj Y) :
    ∃ (D : sources.GermRep) (s : D ⟶ S) (_ : shrink sources s) (p : D ⟶ X) (q : D ⟶ Y),
      (germs sources).map s ≫ f = (germs sources).map p ∧ (germs sources).map s ≫ g = (germs sources).map q := by
  obtain ⟨U,s,hs,p,hp⟩ := representative f
  obtain ⟨V,t,ht,q,hq⟩ := representative g
  obtain ⟨D,l,hl,r,e⟩ := pull_shrink s t ht
  refine ⟨D,l ≫ s,(shrink sources).comp_mem _ _ hl hs,l ≫ p,r ≫ q,precompose_rep hp l,?_⟩
  rw [e]
  exact precompose_rep hq r

theorem Meet.of_eventually (s : D ⟶ S) (hs : shrink sources s) (p : D ⟶ X) (q : D ⟶ Y)
    (hp : (germs sources).map s ≫ f = (germs sources).map p) (hq : (germs sources).map s ≫ g =
      (germs sources).map q)
    (hm : ∀ x ∈ D.carrier, ∀ᶠ z in 𝓝 x,
      p.arrow.base z ∈ X.carrier → q.arrow.base z ∈ Y.carrier → z ∈ D.carrier) : Meet f g := by
  let U : Opens D.ambient.base.space := ⟨interior {z |
    p.arrow.base z ∈ X.carrier → q.arrow.base z ∈ Y.carrier → z ∈ D.carrier},isOpen_interior⟩
  have hu : D.carrier ⊆ U := fun x hx => mem_interior_iff_mem_nhds.mpr (hm x hx)
  exact ⟨D.patch U,D.incl U ≫ s,(shrink sources).comp_mem _ _ (D.incl_shrink U hu) hs,
    D.incl U ≫ p,D.incl U ≫ q,precompose_rep hp _,precompose_rep hq _,
    fun z => interior_subset z.property⟩

theorem Meet.symm (h : Meet f g) : Meet g f := by
  obtain ⟨D,s,hs,p,q,hp,hq,hm⟩ := h
  exact ⟨D,s,hs,q,p,hq,hp,fun z hq' hp' => hm z hp' hq'⟩

private theorem injOn_of_rep (hf : Function.Injective (point f)) (s : D ⟶ S)
    (hs : shrink sources s) (p : D ⟶ X) (e : (germs sources).map s ≫ f = (germs sources).map p) :
    InjOn p.arrow.base.toFun D.carrier := by
  intro x hx y hy hxy
  have he := (point_of_rep f s p e ⟨x,hx⟩).trans
    ((Subtype.ext hxy).trans (point_of_rep f s p e ⟨y,hy⟩).symm)
  exact hs.1 (congrArg Subtype.val (hf he))

theorem Meet.embeddings (h : Meet f g) (hS : IsCompact S.carrier)
    (hf : Function.Injective (point f)) (hg : Function.Injective (point g)) :
    ∃ (D : sources.GermRep) (s : D ⟶ S) (_ : shrink sources s) (p : D ⟶ X) (q : D ⟶ Y),
      (germs sources).map s ≫ f = (germs sources).map p ∧ (germs sources).map s ≫ g = (germs sources).map q ∧
      Function.Injective p.arrow.base.toFun ∧ Function.Injective q.arrow.base.toFun ∧
      ∀ z, p.arrow.base z ∈ X.carrier → q.arrow.base z ∈ Y.carrier → z ∈ D.carrier := by
  obtain ⟨D,s,hs,p,q,hp,hq,hm⟩ := h
  have hD := compact_of_shrink s hs hS
  obtain ⟨U,hu,ip⟩ := injective_open hD p (injOn_of_rep hf s hs p hp)
  obtain ⟨V,hv,iq⟩ := injective_open hD q (injOn_of_rep hg s hs q hq)
  let W := U ⊓ V
  have hw : D.carrier ⊆ W := fun _ hx => ⟨hu hx,hv hx⟩
  refine ⟨D.patch W,D.incl W ≫ s,(shrink sources).comp_mem _ _ (D.incl_shrink W hw) hs,
    D.incl W ≫ p,D.incl W ≫ q,precompose_rep hp _,precompose_rep hq _,?_,?_,fun z => hm z.val⟩
  · intro x y e
    exact Subtype.ext (ip x.property.1 y.property.1 e)
  · intro x y e
    exact Subtype.ext (iq x.property.2 y.property.2 e)

end Wormholes.Source.SmoothStack.GermRep
