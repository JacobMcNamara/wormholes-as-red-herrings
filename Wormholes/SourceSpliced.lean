module

public import Wormholes.SourceBoundaryGluing

/-!
# Gluing along the components of the common boundary (§3.1)

For each component of D the two maps of germs into the result
agree. On points, the two regions cover the result and intersect
exactly along D. We can combine these data into a gluing square
using the disjoint union of the components, and conversely read
off the identifications on each component from such a square.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {S X Y T W Z : sources.GermRep}

open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R U V : Boundary.{w} Component}
  {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
    (sliceFunctor ⋙ Slice.forget sources boundaryModel)}

local notation "germOf" => Functor.obj (germs sources)


/-- The maps from two regions exhibit their gluing along D. -/
structure GluedAlongBoundary (b : BoundaryMaps sliceFunctor D X) (c : BoundaryMaps sliceFunctor D Y)
    (l : germOf X ⟶ germOf T) (r : germOf Y ⟶ germOf T) :
    Prop where
  agree : along b l = along c r
  left : Function.Injective (point l)
  right : Function.Injective (point r)
  cover : ∀ t : T.carrier, (∃ x, point l x = t) ∨ (∃ y, point r y = t)
  meet : ∀ x y, point l x = point r y → ∃ (i : D.Index) (z :
    (boundaryComponents sliceFunctor D i).germRep.carrier),
    point (b i) z = x ∧ point (c i) z = y

variable {a : BoundaryMaps sliceFunctor B X} {b : BoundaryMaps sliceFunctor D X}
  {c : BoundaryMaps sliceFunctor D Y} {d : BoundaryMaps sliceFunctor R Y}
  {l : (germs sources).obj X ⟶ (germs sources).obj T} {r : (germs sources).obj Y ⟶ (germs sources).obj T}

theorem gluedAlongBoundary_of_gluedRegions (boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor D))
    (h : GluedRegions (boundaryUnion.desc b) (boundaryUnion.desc c) l r) :
    GluedAlongBoundary b c l r := by
  refine ⟨?_,h.left,h.right,h.cover,?_⟩
  · funext i
    change b i ≫ l = c i ≫ r
    rw [← boundaryUnion.leg_desc b i,← boundaryUnion.leg_desc c
      i,Category.assoc,Category.assoc,h.gluingSquare.commutes]
  · intro x y he
    obtain ⟨z,rfl,rfl⟩ := h.meet x y he
    obtain ⟨i,z,rfl⟩ := boundaryUnion.cover z
    exact ⟨i,z,(boundaryUnion.point_leg_desc b i z).symm,(boundaryUnion.point_leg_desc c i z).symm⟩

theorem GluedAlongBoundary.gluedRegions (h : GluedAlongBoundary b c l r) (boundaryUnion :
    BoundaryUnion (boundaryComponents sliceFunctor D))
    (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier) (hb : Embedded b) :
    GluedRegions (boundaryUnion.desc b) (boundaryUnion.desc c) l r := by
  apply GluedRegions.of_points _ boundaryUnion.apex.compact hx hy (boundaryUnion.injective_desc b hb.inj
    hb.disjoint)
    h.left h.right h.cover
  · intro x y e
    obtain ⟨i,z,rfl,rfl⟩ := h.meet _ _ e
    exact ⟨point (boundaryUnion.leg i) z,boundaryUnion.point_leg_desc b i z,boundaryUnion.point_leg_desc c i z⟩
  · apply boundaryUnion.ext
    intro i
    rw [← Category.assoc,← Category.assoc,boundaryUnion.leg_desc,boundaryUnion.leg_desc]
    exact congrFun h.agree i

theorem exists_gluedAlongBoundary [LocallyCompactSpace ModelSpace] (h : BoundaryIdentifications a b)
    (k : BoundaryIdentifications c d) :
    ∃ (T : sources.GermRep) (l : germOf X ⟶ germOf T) (r : germOf Y ⟶ germOf T),
      GluedAlongBoundary b c l r ∧ IsCompact T.carrier ∧ BoundaryIdentifications (along a l) (along d r) := by
  let q := family (boundaryComponents sliceFunctor D)
  have m := (opposite_sides q.apex.sides (q.future_desc b h.outgoing)
    (q.past_desc c k.incoming)).1
  obtain ⟨T,ht,l,r,p⟩ := m.hasGluing q.apex.compact h.compact k.compact
    (q.injective_desc b h.outgoingEmbedded.inj h.outgoingEmbedded.disjoint)
    (q.injective_desc c k.incomingEmbedded.inj k.incomingEmbedded.disjoint)
  exact ⟨T,l,r,gluedAlongBoundary_of_gluedRegions q p,ht,h.exterior q k ht p⟩

theorem GluedAlongBoundary.gluesBoundaryPairs (h : GluedAlongBoundary b c l r) (hx : IsCompact X.carrier)
    (hy : IsCompact Y.carrier) :
    GluesBoundaryPairs (along b (inclL hx hy)) (along c (inclR hx hy))
      ((germSumCone hx hy).desc l r) := by
  let m : germOf (GermRep.sum X Y) ⟶ germOf T := (germSumCone hx hy).desc l r
  have el : inclL hx hy ≫ m = l := (germSumCone hx hy).desc_left _ _
  have er : inclR hx hy ≫ m = r := (germSumCone hx hy).desc_right _ _
  have left (x : X.carrier) : point m (point (inclL hx hy) x) = point l x := by
    rw [← point_comp,el]
  have right (y : Y.carrier) : point m (point (inclR hx hy) y) = point r y := by
    rw [← point_comp,er]
  change GluesBoundaryPairs _ _ m
  constructor
  · rw [along_comp,along_comp,el,er,h.agree]
  · intro z
    rcases h.cover z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨_,left x⟩
    · exact ⟨_,right y⟩
  · have cross {x y} (e : point l x = point r y) :
        IdentifiedBoundaryPoints (along b (inclL hx hy)) (along c (inclR hx hy))
          (point (inclL hx hy) x) (point (inclR hx hy) y) := by
      obtain ⟨i,z,rfl,rfl⟩ := h.meet _ _ e
      exact ⟨i,z,point_comp _ _ _,point_comp _ _ _⟩
    intro u v e
    rcases germSumCone_cover hx hy u with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
      rcases germSumCone_cover hx hy v with ⟨y,rfl⟩|⟨y,rfl⟩
    · erw [left,left] at e
      exact Or.inl (congrArg (point (inclL hx hy)) (h.left e))
    · erw [left,right] at e
      exact Or.inr (Or.inl (cross e))
    · erw [right,left] at e
      exact Or.inr (Or.inr (cross e.symm))
    · erw [right,right] at e
      exact Or.inl (congrArg (point (inclR hx hy)) (h.right e))

end Wormholes.Source.SmoothStack.GermRep.Bordism
