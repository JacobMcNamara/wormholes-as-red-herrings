module

public import Wormholes.SourceGermSum
public import Wormholes.SpatialGluingAlongUnion

/-!
# Injectivity of a map from a disjoint union of germs of spacetime

The two compact subsets cover the coproduct. Equal images of points
from different summands would violate disjointness of the two ranges.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

theorem sum_desc_injective {C D X : sources.GermRep}
    (hc : IsCompact C.carrier) (hd : IsCompact D.carrier)
    (a : (germs sources).obj C ⟶ (germs sources).obj X) (s : (germs sources).obj D ⟶ (germs sources).obj X)
    (ha : Function.Injective (point a)) (hs : Function.Injective (point s))
    (h : Disjoint (Set.range (point a)) (Set.range (point s))) :
    Function.Injective (point (X := sum C D) ((germSumCone hc hd).desc a s)) := by
  let p := germSumCone hc hd
  have hl (x : C.carrier) :
      point (X := sum C D) (p.desc a s) (point (Y := sum C D) p.leftMap x) = point a x := by
    exact (point_comp (Y := sum C D) p.leftMap (p.desc a s) x).symm.trans
      (congrArg (fun f => point f x) (p.desc_left a s))
  have hr (x : D.carrier) :
      point (X := sum C D) (p.desc a s) (point (Y := sum C D) p.rightMap x) = point s x := by
    exact (point_comp (Y := sum C D) p.rightMap (p.desc a s) x).symm.trans
      (congrArg (fun f => point f x) (p.desc_right a s))
  intro x y e
  rcases germSumCone_cover hc hd x with ⟨u,rfl⟩ | ⟨u,rfl⟩ <;>
    rcases germSumCone_cover hc hd y with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · rw [hl, hl] at e
    rw [ha e]
  · rw [hl, hr] at e
    exact (Set.disjoint_left.mp h ⟨u,e⟩ ⟨v,rfl⟩).elim
  · rw [hr, hl] at e
    exact (Set.disjoint_left.mp h ⟨v,e.symm⟩ ⟨u,rfl⟩).elim
  · rw [hr, hr] at e
    rw [hs e]

end Wormholes.Source.SmoothStack.GermRep
