module

public import Wormholes.GermBundleJoin
public import Wormholes.GermSpacetimeClosedCoequalizer

/-!
# Self-gluing of two regions with bundles

We keep the full bundle maps on both parts of the union of seams.
The geometric estimate on the resulting frontier uses only the
underlying supports.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open Filter
open scoped Topology

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
universe u v h w t
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
open Spacetime
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action :
  Action (rule smoothModel) sheaves}
  {G : Type t} [Group G] {A B C D K Q : RegionWithBundle action G}
open Outward
variable {f g : D ⟶ K}

/-- A coequalizer of the two maps into the region K, with the
additional condition that the resulting region have empty frontier. -/
structure ClosedCoequalizer (f g : D ⟶ K) where
  apex : RegionWithBundle action G
  map : K ⟶ apex
  match_ends : f ≫ map = g ≫ map
  universal : ∀ {T : RegionWithBundle action G} (z : K ⟶ T), f ≫ z = g ≫ z → ∃! w : apex ⟶ T, map ≫ w = z
  closed : frontier apex.base.region.carrier = ∅

theorem closedCoequalizer_of_pieces [LocallyCompactSpace ModelSpace]
    {a : C ⟶ A} {b : C ⟶ B} {i : A ⟶ K} {j : B ⟶ K} {s : D ⟶ A} {t : D ⟶ B}
    (h : IsPushout a b i j) (hs : s ≫ i = f) (ht : t ≫ j = g)
    (ia : Function.Injective (Region.point a.down.val)) (ib : Function.Injective (Region.point b.down.val))
    (is₀ : Function.Injective (Region.point s.down.val)) (it : Function.Injective (Region.point t.down.val))
    (ds : Disjoint (Region.image a.down.val) (Region.image s.down.val))
    (dt : Disjoint (Region.image b.down.val) (Region.image t.down.val))
    (hc : Region.Facing a.down.val b.down.val) (hd : Region.Facing s.down.val t.down.val)
    (fa : frontier A.base.region.carrier ⊆ Region.image a.down.val ∪ Region.image s.down.val)
    (fb : frontier B.base.region.carrier ⊆ Region.image b.down.val ∪ Region.image t.down.val) :
    Nonempty (ClosedCoequalizer f g) := by
  have p : Function.Injective (Region.point (pairDesc a s).down.val) := by
    rw [pairDesc_down]
    exact Spacetime.pairDesc_injective _ _ ia is₀ ds
  have q : Function.Injective (Region.point (pairDesc b t).down.val) := by
    rw [pairDesc_down]
    exact Spacetime.pairDesc_injective _ _ ib it dt
  have d : Region.Facing (pairDesc a s).down.val (pairDesc b t).down.val := by
    rw [pairDesc_down,pairDesc_down]
    exact Spacetime.pairDesc_facing _ _ hc hd
  obtain ⟨W,l,r,k,e⟩ := exists_result (pairDesc a s) (pairDesc b t) p q d
  obtain ⟨m,_,_,hm,hu⟩ := loop_pushout (sum C D) h hs ht (pairDesc_left a s)
    (pairDesc_right a s) (pairDesc_left b t) (pairDesc_right b t) k
  refine ⟨⟨W,m,hm,hu,e.closed ?_ ?_⟩⟩
  · rw [pairDesc_down]
    exact fa.trans (Spacetime.image_pairDesc a.down s.down).symm.subset
  · rw [pairDesc_down]
    exact fb.trans (Spacetime.image_pairDesc b.down t.down).symm.subset

end Wormholes.Spatial.Germ.RegionWithBundle
