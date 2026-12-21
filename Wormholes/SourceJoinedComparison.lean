module

public import Wormholes.SourceGermImagePushout
public import Wormholes.SourceSelfGluing

/-!
# Gluings are isomorphic with the specified restrictions

The topological pushout criterion is applied to the subset of the
comparison. The comparison itself is obtained from homotopy descent.
No uniqueness of the isomorphism is asserted.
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


variable {p : (germs sources).obj S ⟶ (germs sources).obj X} {q : (germs sources).obj S ⟶
  (germs sources).obj Y} {i : (germs sources).obj X ⟶ (germs sources).obj T} {j : (germs sources).obj Y ⟶
  (germs sources).obj T}

theorem GluedRegions.of_points
    (e : p ≫ i = q ≫ j) (hs : IsCompact S.carrier)
    (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier)
    (hp : Function.Injective (point p))
    (hi : Function.Injective (point i)) (hj : Function.Injective (point j))
    (cover : ∀ t : T.carrier, (∃ x, point i x = t) ∨ (∃ y, point j y = t))
    (meet : ∀ x y, point i x = point j y → ∃ z, point p z = x ∧ point q z = y) :
    GluedRegions p q i j := by
  refine ⟨germGluingSquare_of_images e hs hx hy hi hj hp ?_ ?_,hi,hj,cover,meet⟩
  · ext t
    constructor
    · intro ht
      rcases cover ⟨t,ht⟩ with ⟨x,h⟩|⟨y,h⟩
      · exact Or.inl ⟨x,congrArg Subtype.val h⟩
      · exact Or.inr ⟨y,congrArg Subtype.val h⟩
    · rintro (⟨x,rfl⟩|⟨y,rfl⟩)
      · exact (point i x).property
      · exact (point j y).property
  · ext t
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨⟨point p z,by simp only [point_comp]⟩,⟨point q z,by simp only [e,point_comp]⟩⟩
    · rintro ⟨⟨x,rfl⟩,⟨y,hy⟩⟩
      obtain ⟨z,hz,_⟩ := meet x y (Subtype.ext hy.symm)
      exact ⟨z,by simp only [point_comp,hz]⟩

/-- At the level of points a comparison that agrees on a covering pair
is determined. -/
theorem GluedRegions.point_id {m : germOf T ⟶ germOf T} (h : GluedRegions p q i j)
    (hi : i ≫ m = i) (hj : j ≫ m = j) (t : T.carrier) : point m t = t := by
  rcases h.cover t with ⟨x,rfl⟩|⟨y,rfl⟩
  · rw [← point_comp,hi]
  · rw [← point_comp,hj]

theorem GluedRegions.comparison {l : germOf X ⟶ germOf W} {r : germOf Y ⟶ germOf W}
    (h : GluedRegions p q i j) (k : GluedRegions p q l r) (ht : IsCompact T.carrier) :
    ∃ e : germOf T ≅ germOf W, i ≫ e.hom = l ∧ j ≫ e.hom = r := by
  obtain ⟨m,hm,hn⟩ := h.gluingSquare.exists_desc l r k.gluingSquare.commutes
  obtain ⟨n,hp,hq⟩ := k.gluingSquare.exists_desc i j h.gluingSquare.commutes
  have h₁ : Function.LeftInverse (point n) (point m) := fun x => by
    rw [← point_comp]
    exact h.point_id (by rw [← Category.assoc,hm,hp]) (by rw [← Category.assoc,hn,hq]) x
  have h₂ : Function.RightInverse (point n) (point m) := fun x => by
    rw [← point_comp]
    exact k.point_id (by rw [← Category.assoc,hp,hm]) (by rw [← Category.assoc,hq,hn]) x
  have := (isIso_iff_bijective ht m).mpr ⟨h₁.injective,h₂.surjective⟩
  exact ⟨asIso m,hm,hn⟩

end Wormholes.Source.SmoothStack.GermRep
