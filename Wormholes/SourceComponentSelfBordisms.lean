module

public import Wormholes.SourcePiecesBoundary
public import Wormholes.SourceShortCylinder
public import Wormholes.SourceComposition

/-!
# Disjoint union of the self-bordisms of the components of B

Each component has two boundary identifications. Disjoint union
gives a single bordism B ⟶ B, with no ordering of the components.
For short cylinders the parameter β is the same on all components.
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


structure ComponentSelfBordisms (sliceFunctor : Component ⥤ Slice sources boundaryModel)
    (B : Boundary.{w} Component) where
  part : ∀ i : B.Index, (sliceFunctor.obj (B.piece i)).SelfBordismRep

namespace ComponentSelfBordisms
variable (a : ComponentSelfBordisms sliceFunctor B)

abbrev region (i : B.Index) := (a.part i).region
abbrev Sum := Pieces a.region

def parts : a.Sum := pieces a.region fun i => (a.part i).compact

variable (q : a.Sum)

def incomingMap : BoundaryMaps sliceFunctor B q.apex := fun i => (a.part i).incomingMap ≫ q.leg i
def outgoingMap : BoundaryMaps sliceFunctor B q.apex := fun i => (a.part i).outgoingMap ≫ q.leg i

theorem incomingMap_embedded : Embedded (a.incomingMap q) := by
  refine ⟨fun i => q.inj_comp (i := i) (a.part i).incomingMap_inj,?_⟩
  exact fun i j h => (q.disjoint h).mono (q.subset (a.part i).incomingMap) (q.subset (a.part j).incomingMap)

theorem outgoingMap_embedded : Embedded (a.outgoingMap q) := by
  refine ⟨fun i => q.inj_comp (i := i) (a.part i).outgoingMap_inj,?_⟩
  exact fun i j h => (q.disjoint h).mono (q.subset (a.part i).outgoingMap) (q.subset (a.part j).outgoingMap)

theorem separate : Disjoint (boundaryImage (a.incomingMap q)) (boundaryImage (a.outgoingMap q)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  by_cases e : i = j
  · subst j
    exact disjoint_left.mp (disjoint_post (q.inj i) (a.part i).separate) hi hj
  · exact disjoint_left.mp (q.disjoint e) (q.subset (a.part i).incomingMap hi)
      (q.subset (a.part j).outgoingMap hj)

theorem boundary :
    frontier q.apex.carrier = boundaryImage (a.incomingMap q) ∪ boundaryImage (a.outgoingMap q) := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,y,hy⟩ := q.cover ⟨z,q.compact.isClosed.frontier_subset hz⟩
    have h : y.val ∈ frontier (a.part i).region.carrier :=
      (q.frontier_iff y).mp (by rw [hy]; exact hz)
    rw [(a.part i).boundary] at h
    rcases h with ⟨x,hx⟩|⟨x,hx⟩
    · refine Or.inl (mem_iUnion.mpr ⟨i,x,?_⟩)
      have e : point (a.part i).incomingMap x = y := Subtype.ext hx
      exact congrArg Subtype.val ((point_comp _ _ _).trans
        ((congrArg (point (q.leg i)) e).trans hy))
    · refine Or.inr (mem_iUnion.mpr ⟨i,x,?_⟩)
      have e : point (a.part i).outgoingMap x = y := Subtype.ext hx
      exact congrArg Subtype.val ((point_comp _ _ _).trans
        ((congrArg (point (q.leg i)) e).trans hy))
  · rintro (hz|hz)
    · obtain ⟨i,x,rfl⟩ := mem_iUnion.mp hz
      change (point ((a.part i).incomingMap ≫ q.leg i) x).val ∈ _
      rw [point_comp,q.frontier_iff]
      erw [(a.part i).boundary]
      exact Or.inl ⟨x,rfl⟩
    · obtain ⟨i,x,rfl⟩ := mem_iUnion.mp hz
      change (point ((a.part i).outgoingMap ≫ q.leg i) x).val ∈ _
      rw [point_comp,q.frontier_iff]
      erw [(a.part i).boundary]
      exact Or.inr ⟨x,rfl⟩

theorem boundaryIdentifications : BoundaryIdentifications (a.incomingMap q) (a.outgoingMap q) :=
  ⟨q.compact,a.incomingMap_embedded q,a.outgoingMap_embedded q,
    fun i => q.omits (i := i) (a.part i).incoming,
    fun i => q.omits (i := i) (a.part i).outgoing,
    a.separate q,a.boundary q⟩

variable (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)

def arrow : XBordism sliceFunctor hermitianData B B :=
  (exists_bordism o (a.boundaryIdentifications a.parts)).choose

theorem rep : RepresentsBordism forgetArrow (a.arrow o) (a.incomingMap a.parts) (a.outgoingMap a.parts) :=
  (exists_bordism o (a.boundaryIdentifications a.parts)).choose_spec

end ComponentSelfBordisms
end Wormholes.Source.SmoothStack.GermRep.Bordism
