module

public import Wormholes.SourcePieces

/-!
# Componentwise maps on finite disjoint unions
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {S X Y T W D B : sources.GermRep}

local notation "germOf" => Functor.obj (germs sources)

open Set
universe w
variable {ι κ : Type w} {F : ι → sources.GermRep}

namespace Pieces
variable {F' : ι → sources.GermRep} (q : Pieces F) (r : Pieces F')
  (f : ∀ i, (germs sources).obj (F i) ⟶ (germs sources).obj (F' i))

def map : germOf q.apex ⟶ germOf r.apex := q.desc (fun i => f i ≫ r.leg i)

@[reassoc] theorem leg_map (i : ι) : q.leg i ≫ q.map r f = f i ≫ r.leg i := q.leg_desc _ _

theorem point_map (i : ι) (x : (F i).carrier) :
    point (q.map r f) (point (q.leg i) x) = point (r.leg i) (point (f i) x) := by
  rw [← point_comp,q.leg_map,point_comp]

theorem map_inj (h : ∀ i, Function.Injective (point (f i))) :
    Function.Injective (point (q.map r f)) := by
  apply q.desc_inj
  · intro i x y e
    rw [point_comp,point_comp] at e
    exact h i (r.inj i e)
  · intro i j x y e
    rw [point_comp,point_comp] at e
    exact r.index _ _ e

end Pieces
end Wormholes.Source.SmoothStack.GermRep
