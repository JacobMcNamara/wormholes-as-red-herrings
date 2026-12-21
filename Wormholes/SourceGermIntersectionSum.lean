module

public import Wormholes.SourceGermCommonNeighborhood
public import Wormholes.SourceGermPair

/-!
# The intersection condition for a disjoint union of two gluing boundaries

Choose joint representatives on each common boundary, then take the sum of their
neighborhoods. The two maps on this sum represent the coproduct maps.
Each point of the ambient sum belongs to one of the two ambient 𝓧-manifolds,
where the original meeting condition applies.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {C D X Y U V : sources.GermRep}

local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

theorem sum_desc_rep {a : germOf C ⟶ germOf X} {s : germOf D ⟶ germOf X}
    (hc : IsCompact C.carrier) (hd : IsCompact D.carrier)
    {u : U ⟶ C} {v : V ⟶ D} (hu : shrink sources u) (hv : shrink sources v)
    {p : U ⟶ X} {r : V ⟶ X}
    (ha : (germFunctor).map u ≫ a = (germFunctor).map p) (hs : (germFunctor).map v ≫ s = (germFunctor).map r) :
    (germFunctor).map (sumMap u v) ≫ (germSumCone hc hd).desc a s = (germFunctor).map (pair p r) := by
  apply (germSumCone (compact_of_shrink u hu hc) (compact_of_shrink v hv hd)).ext
  · erw [germSumCone_left, ← Category.assoc, ← Functor.map_comp, sumMap_left,
      Functor.map_comp, Category.assoc, ← germSumCone_left hc hd,
      Outward.UnionCone.desc_left, ha, ← Functor.map_comp, pair_left]
  · erw [germSumCone_right, ← Category.assoc, ← Functor.map_comp, sumMap_right,
      Functor.map_comp, Category.assoc, ← germSumCone_right hc hd,
      Outward.UnionCone.desc_right, hs, ← Functor.map_comp, pair_right]

theorem Meet.sum_desc {a : germOf C ⟶ germOf X} {b : germOf C ⟶ germOf Y} {s : germOf D ⟶ germOf X}
    {t : germOf D ⟶ germOf Y}
    (h : Meet a b) (k : Meet s t) (hc : IsCompact C.carrier) (hd : IsCompact D.carrier) :
    Meet (S := sum C D) ((germSumCone hc hd).desc a s) ((germSumCone hc hd).desc b t) := by
  obtain ⟨U,u,hu,p,q,ha,hb,hm⟩ := h
  obtain ⟨V,v,hv,r,l,hs,ht,hn⟩ := k
  refine ⟨sum U V,sumMap u v,sumMap_shrink hu hv,pair p r,pair q l,
    sum_desc_rep hc hd hu hv ha hs, sum_desc_rep hc hd hu hv hb ht, ?_⟩
  intro z hx hy
  rw [pair_base] at hx hy
  rcases Source.sumCone_cover U.ambient V.ambient z with ⟨x,rfl⟩ | ⟨y,rfl⟩
  · exact Or.inl ⟨x,hm x hx hy,rfl⟩
  · exact Or.inr ⟨y,hn y hx hy,rfl⟩

end Wormholes.Source.SmoothStack.GermRep
