module

public import Wormholes.GermSpacetimeClosedCoequalizer
public import Wormholes.GermRegionFacingSplit
public import Wormholes.GermXStructureInto
public import Wormholes.GermXStructureGlue
public import Wormholes.GermCompactSplit

/-!
# Gluing two boundary components of a single compact region

Refine the open cover by the complements of the two components
to a compact cover by two pieces. Their intersection is in the
interior. Glue along both this intersection and the two prescribed
boundary components.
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

theorem exists_closedCoequalizer [LocallyCompactSpace ModelSpace] (f g : D ⟶ K)
    (ia : Function.Injective (Region.point f.val)) (ib : Function.Injective (Region.point g.val))
    (hd : Disjoint (Region.image f.val) (Region.image g.val))
    (hf : frontier K.region.carrier = Region.image f.val ∪ Region.image g.val)
    (hc : Region.Facing f.val g.val) : Nonempty (ClosedCoequalizer f g) := by
  obtain ⟨U,V,hu,hv,e,du,dv,fu,fv⟩ := compact_split K.region.compact (Region.image_compact f.val)
    (Region.image_compact g.val) hd hf
  have l : U ⊆ K.region.carrier := subset_union_left.trans e.subset
  have r : V ⊆ K.region.carrier := subset_union_right.trans e.subset
  have inU : Region.image f.val ⊆ U :=
    fun _ h => (e.symm.subset (Region.image_subset f.val h)).resolve_right (disjoint_left.mp du h)
  have inV : Region.image g.val ⊆ V :=
    fun _ h => (e.symm.subset (Region.image_subset g.val h)).resolve_left (disjoint_left.mp dv h)
  obtain ⟨s,hs⟩ := factor_part f hu l inU
  obtain ⟨t,ht⟩ := factor_part g hv r inV
  have ms : Region.image s.val = Region.image f.val := image_factor_part hs
  have mt : Region.image t.val = Region.image g.val := image_factor_part ht
  have ds : Disjoint (Region.image s.val) V := ms.symm ▸ du
  have dt : Disjoint (Region.image t.val) U := mt.symm ▸ dv
  have between : ∀ᶠ x in 𝓝ˢ (U ∩ V), x ∈ U ∪ V := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    have hxk := l hx.1
    have hn : x ∉ frontier K.region.carrier := by
      rw [hf]
      exact fun h => h.elim (fun a => disjoint_left.mp du a hx.2)
        (fun a => disjoint_left.mp dv a hx.1)
    have hi : x ∈ interior K.region.carrier :=
      by_contra fun h => hn ((mem_frontier_iff_notMem_interior hxk).mpr h)
    rw [e]
    exact mem_interior_iff_mem_nhds.mp hi
  have hq := restricted_pushout action K.region.compact K.xStructure hu hv (hu.inter hv)
    l r e inter_subset_left inter_subset_right rfl
  have hh : Region.Facing s.val t.val := by
    apply Region.Facing.of_exterior (l := (admitPart K hu l).val) (r := (admitPart K hv r).val)
      _ (Region.exterior_incl l hv e) (Region.exterior_incl r hu ((union_comm V U).trans e)) ds dt
    rw [← comp_val,← comp_val,hs,ht]
    exact hc
  have mu := Region.image_incl (admissibility := rule smoothModel) (hs := hu.inter hv)
    (ht := hu) inter_subset_left
  have mv := Region.image_incl (admissibility := rule smoothModel) (hs := hu.inter hv)
    (ht := hv) inter_subset_right
  refine closedCoequalizer_of_pieces hq hs ht (Region.injective_incl inter_subset_left)
    (Region.injective_incl inter_subset_right) (injective_factor_part hs ia)
    (injective_factor_part ht ib) ?_ ?_ (Region.facing_inter (hu.inter hv) between) hh ?_ ?_
  · exact (congrArg (fun z => Disjoint z (Region.image s.val)) mu).mpr
      (ds.symm.mono_left inter_subset_right)
  · exact (congrArg (fun z => Disjoint z (Region.image t.val)) mv).mpr
      (dt.symm.mono_left inter_subset_left)
  · exact fu.trans (union_subset_union mu.symm.subset ms.symm.subset)
  · exact fv.trans (union_subset_union mv.symm.subset mt.symm.subset)

end Wormholes.Spatial.Germ.Spacetime
