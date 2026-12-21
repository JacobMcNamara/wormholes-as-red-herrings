module

public import Wormholes.SourceTraceComponentsCharts

/-!
# A family of quotients by free, proper actions

For example, a discrete group can act by 𝓧-isomorphisms that vary
with a real parameter. We use properness jointly in the points and
the parameter, and compact sets meeting every orbit locally uniformly
in the parameter. The proof below only needs a unique index for
each pair of points with the same image, so no group law on the
indices is required.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.EnrichedXLocalDiffeomorphTopology

open CategoryTheory Filter Set GermRep
open scoped Topology ContDiff

universe u v h u' v' w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {mapTopology : sources.EnrichedXLocalDiffeomorphTopology}
    {k : ℕ∞} {S : Set ℝ}
  {X : sources.XManifold} {I : Type w} [TopologicalSpace I] [DiscreteTopology I]

def orbitGraph (S : Set ℝ) (a : I → ℝ → (X ⟶ X))
    (z : I × S × X.base.space) : S × X.base.space × X.base.space :=
  (z.2.1,z.2.2,(a z.1 z.2.1.val).base z.2.2)

theorem overlap_of_proper {B : S → sources.XManifold} (q : ∀ s, X ⟶ B s)
    (a : I → ℝ → (X ⟶ X))
    (varies : ∀ i, mapTopology.LocallyVaries k (a i))
    (proper : IsProperMap (orbitGraph S a))
    (inv : ∀ i (s : S), a i s.val ≫ q s = q s)
    (orbit : ∀ (s : S) x y, (q s).base x = (q s).base y →
      ∃! i, (a i s.val).base x = y) :
    mapTopology.Overlap k q q := by
  constructor
  · have e : {z : S × X.base.space × X.base.space |
        (q z.1).base z.2.1 = (q z.1).base z.2.2} = range (orbitGraph S a) := by
      ext ⟨s,x,y⟩
      constructor
      · intro he
        obtain ⟨i,hi,_⟩ := orbit s x y he
        exact ⟨(i,s,x),Prod.ext rfl (Prod.ext rfl hi)⟩
      · rintro ⟨⟨i,t,z⟩,h⟩
        obtain ⟨rfl,rfl,rfl⟩ : t = s ∧ z = x ∧ (a i t.val).base z = y := by
          simpa only [orbitGraph,Prod.mk.injEq] using h
        exact congrArg (fun r : X ⟶ B t => r.base z) (inv i t).symm
    rw [e]
    exact proper.isClosedMap.isClosed_range
  · intro t x y e
    obtain ⟨i,_,hi⟩ := orbit t x y e
    obtain ⟨U,hx,hu⟩ := (varies i).on_open t.val x
    refine ⟨U,hx,_,hu,?_,?_⟩
    · exact Eventually.of_forall fun s => by rw [Category.assoc,inv]
    · let bad := orbitGraph S a '' {z | z.1 ≠ i}
      have hc : IsClosed bad := proper.isClosedMap _
        ((isOpen_discrete ({i} : Set I)).preimage continuous_fst).isClosed_compl
      have hm : (t,x,y) ∉ bad := by
        rintro ⟨⟨j,s,z⟩,hj,h⟩
        obtain ⟨rfl,rfl,hy⟩ : s = t ∧ z = x ∧ (a j s.val).base z = y := by
          simpa only [orbitGraph,Prod.mk.injEq] using h
        exact hj (hi j hy)
      filter_upwards [hc.isOpen_compl.mem_nhds hm] with z hz
      intro he _
      obtain ⟨j,hj,_⟩ := orbit z.1 z.2.1 z.2.2 he
      have eq : j = i := by
        by_contra hn
        exact hz ⟨(j,z.1,z.2.1),hn,Prod.ext rfl (Prod.ext rfl hj)⟩
      exact eq ▸ hj

theorem charted_of_proper (m : S → sources.ClosedXManifold) (q : ∀ s, X ⟶ sources.underlying (m s))
    (a : I → ℝ → (X ⟶ X)) (varies : ∀ i, mapTopology.LocallyVaries k (a i))
    (proper : IsProperMap (orbitGraph S a))
    (inv : ∀ i (s : S), a i s.val ≫ q s = q s)
    (orbit : ∀ (s : S) x y, (q s).base x = (q s).base y →
      ∃! i, (a i s.val).base x = y)
    (core : ∀ t : S, ∃ K : Set X.base.space, IsCompact K ∧
      ∀ᶠ s in 𝓝 t, ∀ y, ∃ x ∈ K, (q s).base x = y) :
    mapTopology.Charted k (fun s => sources.classOf (m s).1 (m s).2) := by
  refine ⟨m,⟨Unit,fun _ => X,fun _ => q,?_,fun _ _ =>
    overlap_of_proper q a varies proper inv orbit⟩,fun _ => rfl⟩
  intro t
  obtain ⟨K,hK,h⟩ := core t
  refine ⟨fun _ => K,fun _ => hK,?_⟩
  filter_upwards [h] with s hs
  exact fun y => ⟨(),hs y⟩

end Wormholes.Source.SmoothStack.EnrichedXLocalDiffeomorphTopology
