module

public import Wormholes.SourceGermJoin
public import Wormholes.SpatialGluingAlongUnion

/-!
# Points of a self-gluing of 𝓧-manifolds with distinguished subsets

Joining the same two pieces along a second common boundary leaves only its pairs
of points to be identified in the first join. A point of the first common boundary
already has the same image from either side.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {C D X Y K T : sources.GermRep}

local notation "germOf" => Functor.obj (germs sources)

private theorem desc_point_left (hc : IsCompact C.carrier) (hd : IsCompact D.carrier)
    (a : germOf C ⟶ germOf X) (s : germOf D ⟶ germOf X) (x : C.carrier) :
    point (X := sum C D) ((germSumCone hc hd).desc a s)
      (point (Y := sum C D) (germSumCone hc hd).leftMap x) = point a x :=
  (point_comp (Y := sum C D) (germSumCone hc hd).leftMap ((germSumCone hc hd).desc a s) x).symm.trans
    (congrArg (fun u => point u x) ((germSumCone hc hd).desc_left a s))

private theorem desc_point_right (hc : IsCompact C.carrier) (hd : IsCompact D.carrier)
    (a : germOf C ⟶ germOf X) (s : germOf D ⟶ germOf X) (x : D.carrier) :
    point (X := sum C D) ((germSumCone hc hd).desc a s)
      (point (Y := sum C D) (germSumCone hc hd).rightMap x) = point s x :=
  (point_comp (Y := sum C D) (germSumCone hc hd).rightMap ((germSumCone hc hd).desc a s) x).symm.trans
    (congrArg (fun u => point u x) ((germSumCone hc hd).desc_right a s))

theorem loop_points {a : germOf C ⟶ germOf X} {b : germOf C ⟶ germOf Y}
    {i : germOf X ⟶ germOf K} {j : germOf Y ⟶ germOf K} {s : germOf D ⟶ germOf X} {t : germOf D ⟶ germOf Y}
    {f g : germOf D ⟶ germOf K} {l : germOf X ⟶ germOf T} {r : germOf Y ⟶ germOf T} {m : germOf K ⟶ germOf T}
    (hc : IsCompact C.carrier) (hd : IsCompact D.carrier) (h : GluedRegions a b i j)
    (hs : s ≫ i = f) (ht : t ≫ j = g)
    (k : GluedRegions (S := sum C D) ((germSumCone hc hd).desc a s)
      ((germSumCone hc hd).desc b t) l r)
    (hl : i ≫ m = l) (hr : j ≫ m = r) :
    Function.Surjective (point m) ∧ ∀ x y, point m x = point m y →
      x = y ∨ (∃ z, point f z = x ∧ point g z = y) ∨
        (∃ z, point f z = y ∧ point g z = x) := by
  have left (x : X.carrier) : point m (point i x) = point l x := by
    rw [← point_comp, hl]
  have right (y : Y.carrier) : point m (point j y) = point r y := by
    rw [← point_comp, hr]
  have cross (x : X.carrier) (y : Y.carrier) (e : point l x = point r y) :
      point i x = point j y ∨ ∃ z, point f z = point i x ∧ point g z = point j y := by
    obtain ⟨w,hx,hy⟩ := k.meet x y e
    rcases germSumCone_cover hc hd w with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · rw [desc_point_left] at hx hy
      left
      rw [← hx, ← hy, ← point_comp, ← point_comp, h.gluingSquare.commutes]
    · rw [desc_point_right] at hx hy
      right
      exact ⟨z,by rw [← hs,point_comp,hx],by rw [← ht,point_comp,hy]⟩
  constructor
  · intro z
    rcases k.cover z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact ⟨point i x,left x⟩
    · exact ⟨point j y,right y⟩
  intro x y e
  rcases h.cover x with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
    rcases h.cover y with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · rw [left,left] at e
    exact Or.inl (congrArg (point i) (k.left e))
  · rw [left,right] at e
    exact (cross x y e).imp_right Or.inl
  · rw [right,left] at e
    exact (cross y x e.symm).imp Eq.symm Or.inr
  · rw [right,right] at e
    exact Or.inl (congrArg (point j) (k.right e))

end Wormholes.Source.SmoothStack.GermRep
