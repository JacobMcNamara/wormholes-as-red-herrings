module

public import Wormholes.GermBundleClosedCoequalizer
public import Wormholes.GermBundleRestrict
public import Wormholes.GermCompactSplit

/-!
# Gluing the ends of one region with a discrete principal bundle

Restrict the same bundle to two compact portions. Their intersection
reconstructs the original bundle by the pushout theorem. Adding the
given identification of the ends gives the required coequalizer.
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

theorem exists_closedCoequalizer [LocallyCompactSpace ModelSpace] (f g : D ⟶ K)
    (ia : Function.Injective (Region.point f.down.val)) (ib : Function.Injective (Region.point g.down.val))
    (hd : Disjoint (Region.image f.down.val) (Region.image g.down.val))
    (hf : frontier K.base.region.carrier = Region.image f.down.val ∪ Region.image g.down.val)
    (hc : Region.Facing f.down.val g.down.val) : Nonempty (ClosedCoequalizer f g) := by
  obtain ⟨U,V,hu,hv,e,du,dv,fu,fv⟩ := compact_split K.base.region.compact (Region.image_compact f.down.val)
    (Region.image_compact g.down.val) hd hf
  have l : U ⊆ K.base.region.carrier := subset_union_left.trans e.subset
  have r : V ⊆ K.base.region.carrier := subset_union_right.trans e.subset
  have inU : Region.image f.down.val ⊆ U :=
    fun _ h => (e.symm.subset (Region.image_subset f.down.val h)).resolve_right (disjoint_left.mp du h)
  have inV : Region.image g.down.val ⊆ V :=
    fun _ h => (e.symm.subset (Region.image_subset g.down.val h)).resolve_left (disjoint_left.mp dv h)
  obtain ⟨s,hs⟩ := factor_part f hu l inU
  obtain ⟨t,ht⟩ := factor_part g hv r inV
  have ps : s.down ≫ K.base.admitPart hu l = f.down :=
    congrArg (fun u : D ⟶ K => u.down) hs
  have pt : t.down ≫ K.base.admitPart hv r = g.down :=
    congrArg (fun u : D ⟶ K => u.down) ht
  have ms : Region.image s.down.val = Region.image f.down.val := StructuredRegion.image_factor_part ps
  have mt : Region.image t.down.val = Region.image g.down.val := StructuredRegion.image_factor_part pt
  have ds : Disjoint (Region.image s.down.val) V := ms.symm ▸ du
  have dt : Disjoint (Region.image t.down.val) U := mt.symm ▸ dv
  have between : ∀ᶠ x in 𝓝ˢ (U ∩ V), x ∈ U ∪ V := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    have hxk := l hx.1
    have hn : x ∉ frontier K.base.region.carrier := by
      rw [hf]
      exact fun h => h.elim (fun a => disjoint_left.mp du a hx.2)
        (fun a => disjoint_left.mp dv a hx.1)
    have hi : x ∈ interior K.base.region.carrier :=
      by_contra fun h => hn ((mem_frontier_iff_notMem_interior hxk).mpr h)
    rw [e]
    exact mem_interior_iff_mem_nhds.mp hi
  obtain ⟨C,a,b,w,po,k,mu,mv,hc'⟩ := K.overlap_parts hu hv l r e
  have hh : Region.Facing s.down.val t.down.val := by
    apply Region.Facing.of_exterior (l := (K.base.admitPart hu l).val)
      (r := (K.base.admitPart hv r).val) _ (Region.exterior_incl l hv e)
      (Region.exterior_incl r hu ((union_comm V U).trans e)) ds dt
    rw [← ps,← pt] at hc
    exact hc
  refine closedCoequalizer_of_pieces (lift_pushout po k w) hs ht k.first.injective k.second.injective
    (StructuredRegion.injective_factor_part ps ia) (StructuredRegion.injective_factor_part pt ib) ?_ ?_
    (hc' between) hh ?_ ?_
  · exact (congrArg (fun z => Disjoint z (Region.image s.down.val)) mu).mpr
      (ds.symm.mono_left inter_subset_right)
  · exact (congrArg (fun z => Disjoint z (Region.image t.down.val)) mv).mpr
      (dt.symm.mono_left inter_subset_left)
  · exact fu.trans (union_subset_union mu.symm.subset ms.symm.subset)
  · exact fv.trans (union_subset_union mv.symm.subset mt.symm.subset)

end Wormholes.Spatial.Germ.RegionWithBundle
