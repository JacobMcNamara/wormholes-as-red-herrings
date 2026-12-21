module

public import Wormholes.GermBundlePushout
public import Wormholes.GermBundleSpan
public import Wormholes.GermSpacetimePair

/-!
# Empty and disjoint unions of spacetimes with bundles

The unique map from the empty 𝓧-manifold has no fiber data.
The pushout over it therefore gives a coproduct with the original
spacetime inclusions as its underlying maps.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open CategoryTheory Spacetime

universe u v h w t
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action : Action (rule smoothModel) sheaves}
  {G : Type t} [Group G]

def empty (action : Action (rule smoothModel) sheaves) (G : Type t) [Group G] : RegionWithBundle action G where
  base := emptyStructuredRegion action
  bundle := LocalSystem.trivial G _

def fromEmpty (T : RegionWithBundle action G) : empty action G ⟶ T where
  down := StructuredRegion.fromEmpty (emptyStructuredRegion action) rfl T.base
  gauge _ := 1
  valid x := (Set.notMem_empty _ x.property).elim

theorem empty_ext {T : RegionWithBundle action G} (f g : empty action G ⟶ T) : f = g :=
  hom_ext ((StructuredRegion.initial (emptyStructuredRegion action) rfl T.base).2.elim f.down g.down)
    (fun x => (Set.notMem_empty _ x.property).elim)

theorem initial (action : Action (rule smoothModel) sheaves) (G : Type t) [Group G]
    (T : RegionWithBundle action G) :
    ∃! _f : empty action G ⟶ T, True :=
  ⟨fromEmpty T, trivial, fun f _ => empty_ext f _⟩

theorem fromEmpty_injective (T : RegionWithBundle action G) :
    Function.Injective (Region.point (fromEmpty T).down.val) :=
  fun x _ _ => (Set.notMem_empty _ x.property).elim

def sum (A B : RegionWithBundle action G) : Outward.UnionCone A B := by
  let h := empty_result (fromEmpty A).down (fromEmpty B).down rfl
  let k := pair_of_cover (fromEmpty_injective A) (fromEmpty_injective B) h
    (sumCone_cover A.base B.base)
  let s := span (fromEmpty A) (fromEmpty B) h.pushout k
  refine ⟨s.apex,s.leftMap,s.rightMap,?_⟩
  intro T a b
  obtain ⟨z,hl,hr⟩ := s.pushout.exists_desc a b (empty_ext _ _)
  exact ⟨z,⟨hl,hr⟩,fun _ hv => s.pushout.hom_ext (hv.1.trans hl.symm) (hv.2.trans hr.symm)⟩

theorem sum_base (A B : RegionWithBundle action G) :
    (sum A B).apex.base = (sumCone A.base B.base).apex := rfl

theorem sum_left (A B : RegionWithBundle action G) :
    (sum A B).leftMap.down = (sumCone A.base B.base).leftMap := rfl

theorem sum_right (A B : RegionWithBundle action G) :
    (sum A B).rightMap.down = (sumCone A.base B.base).rightMap := rfl

theorem sum_cover (A B : RegionWithBundle action G) (x : (sum A B).apex.support) :
    (∃ y, Region.point (sum A B).leftMap.down.val y = x) ∨
    (∃ y, Region.point (sum A B).rightMap.down.val y = x) :=
  sumCone_cover A.base B.base x

end Wormholes.Spatial.Germ.RegionWithBundle
