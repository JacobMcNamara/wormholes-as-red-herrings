module

public import Wormholes.GermSpacetimeGluingPair
public import Wormholes.GermSpacetimeGluingComponents
public import Wormholes.GermSelfGluingPushout

/-!
# Closure by adding a second identification to a two-piece presentation

The two common boundaries are embedded disjointly in each piece and cover the
frontiers. The comparison from the first pushout to the second is
the universal identification of the remaining ends.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Filter
open scoped Topology

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action :
  Action (rule smoothModel) sheaves}
  {A B C D K Q : StructuredRegion action}
open StructuredRegion Outward
variable {f g : D ⟶ K}

/-- A coequalizer of the two maps into the region K, with the
additional condition that the resulting region have empty frontier. -/
structure ClosedCoequalizer (f g : D ⟶ K) where
  apex : StructuredRegion action
  map : K ⟶ apex
  match_ends : f ≫ map = g ≫ map
  universal : ∀ {T : StructuredRegion action} (z : K ⟶ T), f ≫ z = g ≫ z → ∃! w : apex ⟶ T, map ≫ w = z
  closed : frontier apex.region.carrier = ∅

theorem Result.closed {a : D ⟶ A} {b : D ⟶ B} {l : A ⟶ Q} {r : B ⟶ Q}
    (h : Result a b l r) (ha : frontier A.region.carrier ⊆ Region.image a.val)
    (hb : frontier B.region.carrier ⊆ Region.image b.val) : frontier Q.region.carrier = ∅ := by
  rw [h.boundary,sdiff_eq_empty.mpr ha,sdiff_eq_empty.mpr hb]
  simp [Region.direct]

theorem closedCoequalizer_of_pieces [LocallyCompactSpace ModelSpace]
    {a : C ⟶ A} {b : C ⟶ B} {i : A ⟶ K} {j : B ⟶ K} {s : D ⟶ A} {t : D ⟶ B}
    (h : IsPushout a b i j) (hs : s ≫ i = f) (ht : t ≫ j = g)
    (ia : Function.Injective (Region.point a.val)) (ib : Function.Injective (Region.point b.val))
    (is₀ : Function.Injective (Region.point s.val)) (it : Function.Injective (Region.point t.val))
    (ds : Disjoint (Region.image a.val) (Region.image s.val))
    (dt : Disjoint (Region.image b.val) (Region.image t.val))
    (hc : Region.Facing a.val b.val) (hd : Region.Facing s.val t.val)
    (fa : frontier A.region.carrier ⊆ Region.image a.val ∪ Region.image s.val)
    (fb : frontier B.region.carrier ⊆ Region.image b.val ∪ Region.image t.val) :
    Nonempty (ClosedCoequalizer f g) := by
  obtain ⟨W,l,r,e⟩ := exists_result (pairDesc a s) (pairDesc b t)
    (pairDesc_injective a s ia is₀ ds) (pairDesc_injective b t ib it dt)
    (pairDesc_facing a s hc hd)
  obtain ⟨m,_,_,hm,hu⟩ := loop_pushout (sumCone C D) h hs ht (pairDesc_left a s)
    (pairDesc_right a s) (pairDesc_left b t) (pairDesc_right b t) e.pushout
  exact ⟨⟨W,m,hm,hu,e.closed (by rw [image_pairDesc]; exact fa)
    (by rw [image_pairDesc]; exact fb)⟩⟩

end Wormholes.Spatial.Germ.Spacetime
