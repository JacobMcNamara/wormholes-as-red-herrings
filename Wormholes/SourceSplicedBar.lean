module

public import Wormholes.SourceComposition
public import Wormholes.SourceGermOutgoingConjugation
public import Wormholes.SpatialUnionConjugation

/-!
# Conjugation commutes with gluing

Conjugation carries each subset homeomorphically to the original
one. At a common boundary  the same identification of the conjugate boundary is used on both sides.
It transports both the equality of germ morphisms and the exact
intersection of the two subsets.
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

local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

variable (conjugation : sources.Conjugation) (β : Component ⥤ Component)
  (δ : β ⋙ (sliceFunctor ⋙ Slice.forget sources boundaryModel) ≅ (sliceFunctor ⋙ Slice.forget sources
    boundaryModel) ⋙ conjugation.germReflection.functor)

abbrev conjugateMap (m : germOf X ⟶ germOf T) : germOf (conjugation.barGermRep.obj X) ⟶
    germOf (conjugation.barGermRep.obj T) :=
  conjugation.germBar.map m

abbrev conjugateEdges (a : BoundaryMaps sliceFunctor B X) :
    BoundaryMaps sliceFunctor ((Boundary.map β).obj B) (conjugation.barGermRep.obj X) :=
  ComponentMaps.conjugate conjugation.germReflection β (componentGerm) δ (A := B) (M := germOf X) a

theorem conjugate_along (a : BoundaryMaps sliceFunctor B X) (l : germOf X ⟶ germOf T) :
    along (conjugateEdges conjugation β δ a) (conjugateMap conjugation l) = conjugateEdges conjugation β δ
      (along a l) :=
  post_conjugate conjugation.germReflection β (componentGerm) δ (A := B) a l

theorem conjugate_inj (l : germOf X ⟶ germOf T) (hl : Function.Injective (point l)) :
    Function.Injective (point (conjugateMap conjugation l)) := by
  intro x y e
  have he := congrArg (conjugation.subsetHomeo T) e
  erw [conjugation.bar_point,conjugation.bar_point] at he
  exact (conjugation.subsetHomeo X).injective (hl he)

theorem GluedAlongBoundary.bar {b : BoundaryMaps sliceFunctor D X} {c : BoundaryMaps sliceFunctor D Y}
    {l : germOf X ⟶ germOf T} {r : germOf Y ⟶ germOf T}
    (h : GluedAlongBoundary b c l r) :
    GluedAlongBoundary (conjugateEdges conjugation β δ b) (conjugateEdges conjugation β δ c)
      (conjugateMap conjugation l) (conjugateMap conjugation r) := by
  refine ⟨?_,conjugate_inj conjugation l h.left,conjugate_inj conjugation r h.right,?_,?_⟩
  · rw [conjugate_along,conjugate_along,h.agree]
  · intro t
    rcases h.cover (conjugation.subsetHomeo T t) with ⟨x,hx⟩|⟨y,hy⟩
    · obtain ⟨u,rfl⟩ := (conjugation.subsetHomeo X).surjective x
      exact Or.inl ⟨u,(conjugation.subsetHomeo T).injective ((conjugation.bar_point l u).trans hx)⟩
    · obtain ⟨v,rfl⟩ := (conjugation.subsetHomeo Y).surjective y
      exact Or.inr ⟨v,(conjugation.subsetHomeo T).injective ((conjugation.bar_point r v).trans hy)⟩
  · intro x y e
    have he := congrArg (conjugation.subsetHomeo T) e
    erw [conjugation.bar_point,conjugation.bar_point] at he
    obtain ⟨i,z,hx,hy⟩ := h.meet _ _ he
    let φ : germOf (boundaryComponents sliceFunctor ((Boundary.map β).obj D) i).germRep ≅
        germOf (conjugation.barGermRep.obj (boundaryComponents sliceFunctor D i).germRep) := δ.app (D.piece i)
    obtain ⟨u,rfl⟩ := (conjugation.subsetHomeo (boundaryComponents sliceFunctor D i).germRep).surjective z
    obtain ⟨w,rfl⟩ := (homeomorph φ).surjective u
    refine ⟨i,w,(conjugation.subsetHomeo X).injective ?_,(conjugation.subsetHomeo Y).injective ?_⟩
    · change conjugation.subsetHomeo X (point (φ.hom ≫ conjugateMap conjugation (b i)) w) = _
      rw [point_comp]
      exact (conjugation.bar_point (b i) _).trans hx
    · change conjugation.subsetHomeo Y (point (φ.hom ≫ conjugateMap conjugation (c i)) w) = _
      rw [point_comp]
      exact (conjugation.bar_point (c i) _).trans hy

end Wormholes.Source.SmoothStack.GermRep.Bordism
