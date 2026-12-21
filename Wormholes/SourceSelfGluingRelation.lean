module

public import Wormholes.SourceSelfGluingRemainingBoundary
public import Wormholes.SourceGermRepresentative
public import Wormholes.SourceGermFamily

/-!
# Gluing pairs of boundary components of one region (§3.1)

The two boundary identifications determine which points to identify
and how to identify the 𝓧-structures. We formulate the gluing
component by component and prove that this is equivalent to
`SelfGluing` for their disjoint union.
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


/-- Points corresponding to the same point of one component of D under the two boundary identifications. -/
def IdentifiedBoundaryPoints (b c : BoundaryMaps sliceFunctor D X) (x y : X.carrier) : Prop :=
  ∃ (i : D.Index) (z : (boundaryComponents sliceFunctor D i).germRep.carrier),
    point (b i) z = x ∧ point (c i) z = y

/-- The two composites with m agree as maps of germs of spacetime,
including the identification of 𝓧-structures. On the underlying
compact region m is surjective and identifies precisely the
specified pairs of points. -/
structure GluesBoundaryPairs (b c : BoundaryMaps sliceFunctor D X) (m : germOf X ⟶ germOf T) : Prop where
  agree : along b m = along c m
  onto : Function.Surjective (point m)
  fibers : ∀ x y, point m x = point m y →
    x = y ∨ IdentifiedBoundaryPoints b c x y ∨ IdentifiedBoundaryPoints b c y x

variable {a : BoundaryMaps sliceFunctor B X} {b c : BoundaryMaps sliceFunctor D X}
  {m : (germs sources).obj X ⟶ (germs sources).obj T}

theorem identifiedBoundaryPoints_desc (boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor D))
    (b c : BoundaryMaps sliceFunctor D X) (x y : X.carrier) :
    IdentifiedBoundaryPoints b c x y ↔ ∃ z, point (boundaryUnion.desc b) z = x ∧
      point (boundaryUnion.desc c) z = y := by
  constructor
  · rintro ⟨i,z,rfl,rfl⟩
    exact ⟨point (boundaryUnion.leg i) z,boundaryUnion.point_leg_desc b i z,boundaryUnion.point_leg_desc c i z⟩
  · rintro ⟨z,rfl,rfl⟩
    obtain ⟨i,z,rfl⟩ := boundaryUnion.cover z
    exact ⟨i,z,(boundaryUnion.point_leg_desc b i z).symm,(boundaryUnion.point_leg_desc c i z).symm⟩

theorem gluesBoundaryPairs_iff (boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor D)) :
    GluesBoundaryPairs b c m ↔ SelfGluing (boundaryUnion.desc b) (boundaryUnion.desc c) m := by
  constructor
  · intro h
    refine ⟨?_,h.onto,fun x y e => ?_⟩
    · apply boundaryUnion.ext
      intro i
      rw [← Category.assoc,← Category.assoc,boundaryUnion.leg_desc,boundaryUnion.leg_desc]
      exact congrFun h.agree i
    · simpa only [identifiedBoundaryPoints_desc boundaryUnion] using h.fibers x y e
  · intro h
    refine ⟨?_,h.onto,fun x y e => ?_⟩
    · funext i
      change b i ≫ m = c i ≫ m
      rw [← boundaryUnion.leg_desc b i,← boundaryUnion.leg_desc c i,Category.assoc,Category.assoc,h.agree]
    · simpa only [identifiedBoundaryPoints_desc boundaryUnion] using h.fibers x y e

theorem GluesBoundaryPairs.swap (h : GluesBoundaryPairs b c m) : GluesBoundaryPairs c b m := by
  refine ⟨h.agree.symm,h.onto,?_⟩
  intro x y e
  rcases h.fibers x y e with rfl|⟨i,z,hx,hy⟩|⟨i,z,hy,hx⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨i,z,hy,hx⟩)
  · exact Or.inr (Or.inl ⟨i,z,hx,hy⟩)

theorem GluesBoundaryPairs.single (h : GluesBoundaryPairs b c m) {x y : X.carrier}
    (hb : x.val ∉ boundaryImage b) (hc : x.val ∉ boundaryImage c)
    (e : point m x = point m y) : x = y := by
  rcases h.fibers x y e with h'|⟨i,z,hz,_⟩|⟨i,z,_,hz⟩
  · exact h'
  · exact (hb (boundaryImage_mem b i ⟨z,congrArg Subtype.val hz⟩)).elim
  · exact (hc (boundaryImage_mem c i ⟨z,congrArg Subtype.val hz⟩)).elim

theorem GluesBoundaryPairs.embedded (h : GluesBoundaryPairs b c m) (ha : Embedded a)
    (hb : Disjoint (boundaryImage a) (boundaryImage b)) (hc : Disjoint (boundaryImage a) (boundaryImage c)) :
    Embedded (along a m) := by
  have hin (i : B.Index) (z : (boundaryComponents sliceFunctor B i).germRep.carrier) :
      (point (a i) z).val ∈ boundaryImage a := boundaryImage_mem a i ⟨z,rfl⟩
  constructor
  · intro i x y e
    change point (a i ≫ m) x = point (a i ≫ m) y at e
    rw [point_comp,point_comp] at e
    exact ha.inj i (h.single (disjoint_left.mp hb (hin i x)) (disjoint_left.mp hc (hin i x)) e)
  · intro i j hij
    apply disjoint_points.mpr
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    change point (a j ≫ m) y = point (a i ≫ m) x at e
    rw [point_comp,point_comp] at e
    have e' := h.single (disjoint_left.mp hb (hin i x)) (disjoint_left.mp hc (hin i x)) e.symm
    exact disjoint_left.mp (disjoint_points.mp (ha.disjoint hij)) ⟨x,e'⟩ ⟨y,rfl⟩

theorem GluesBoundaryPairs.source (h : GluesBoundaryPairs b c m) (i : germOf X ≅ germOf Y) :
    GluesBoundaryPairs (along b i.hom) (along c i.hom) (i.inv ≫ m) := by
  constructor
  · funext j
    change (b j ≫ i.hom) ≫ i.inv ≫ m = (c j ≫ i.hom) ≫ i.inv ≫ m
    rw [Category.assoc,Category.assoc (c j),i.hom_inv_id_assoc]
    exact congrFun h.agree j
  · intro z
    obtain ⟨x,rfl⟩ := h.onto z
    exact ⟨point i.hom x,by rw [← point_comp, i.hom_inv_id_assoc]⟩
  · intro x y e
    rw [point_comp,point_comp] at e
    have lift {u v : Y.carrier} (a : IdentifiedBoundaryPoints b c (point i.inv u) (point i.inv v)) :
        IdentifiedBoundaryPoints (along b i.hom) (along c i.hom) u v := by
      obtain ⟨j,z,hu,hv⟩ := a
      refine ⟨j,z,?_,?_⟩
      · change point (b j ≫ i.hom) z = u
        rw [point_comp,hu,← point_comp,i.inv_hom_id,point_id]
      · change point (c j ≫ i.hom) z = v
        rw [point_comp,hv,← point_comp,i.inv_hom_id,point_id]
    exact (h.fibers _ _ e).imp (fun he => (homeomorph i).symm.injective he) (Or.imp lift lift)

theorem GluesBoundaryPairs.compare (h : GluesBoundaryPairs b c m) {n : germOf X ⟶ germOf W}
    (k : GluesBoundaryPairs b c n)
    (hx : IsCompact X.carrier) (ht : IsCompact T.carrier)
    (hb : Embedded b) (d : Disjoint (boundaryImage b) (boundaryImage c))
    (e : Disjoint (boundaryImage a) (boundaryImage c)) :
    ∃ φ : germOf T ≅ germOf W, along (along a m) φ.hom = along a n := by
  let q := family (boundaryComponents sliceFunctor D)
  let r := family (boundaryComponents sliceFunctor B)
  have ha : IsCompact (boundaryImage a) := by
    rw [show boundaryImage a = spatialImage (r.desc a) from (r.image_desc a).symm]
    exact spatialImage_compact r.apex.compact _
  have eb : spatialImage (q.desc b) = boundaryImage b := q.image_desc b
  have ec : spatialImage (q.desc c) = boundaryImage c := q.image_desc c
  obtain ⟨φ,hφ⟩ := ((gluesBoundaryPairs_iff q).mp h).comparison ((gluesBoundaryPairs_iff q).mp k) q.apex.compact
    hx ht (q.injective_desc b hb.inj hb.disjoint)
    (disjoint_points.mp (by rw [eb,ec]; exact d)) ha (by rw [ec]; exact e)
  exact ⟨φ,funext fun i => hφ (a i) (boundaryImage_mem a i)⟩

end Wormholes.Source.SmoothStack.GermRep.Bordism
