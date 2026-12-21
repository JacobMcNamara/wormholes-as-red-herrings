module

public import Wormholes.SourceCollarIntersection
public import Wormholes.SourceCylinderCutAtOneComponent
public import Wormholes.SourceComponentSelfBordisms
public import Wormholes.SourceGermCutEntry

/-!
# The subregion obtained by cutting all outgoing ends

Each original end is present in its own removed strip. Pairwise
disjoint neighborhoods ensure that the new boundary components and the incoming
boundary survive the simultaneous cut.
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


namespace ComponentSelfBordisms

open CollarRegions
variable {a : BoundaryMaps sliceFunctor B X} {b : BoundaryMaps sliceFunctor D X}
  {g : ComponentSelfBordisms sliceFunctor D}

/-- The image in the compact region of the i-th boundary component. -/
abbrev boundaryComponentImage (b : BoundaryMaps sliceFunctor D X) (i : D.Index) :=
  spatialImage (X := X) (S := (boundaryComponents sliceFunctor D i).germRep) (b i)

theorem boundaryComponentImage_compact (b : BoundaryMaps sliceFunctor D X) (i : D.Index) :
    IsCompact (boundaryComponentImage b i) :=
  spatialImage_compact (boundaryComponents sliceFunctor D i).compact _

theorem boundaryImage_compact (a : BoundaryMaps sliceFunctor B X) : IsCompact (boundaryImage a) :=
  isCompact_iUnion (boundaryComponentImage_compact a)

structure Removals (g : ComponentSelfBordisms sliceFunctor D) (a : BoundaryMaps sliceFunctor B X)
    (b : BoundaryMaps sliceFunctor D X) where
  boundaryIdentifications : BoundaryIdentifications a b
  avoid : D.Index → Set X.ambient.base.space
  avoids : ∀ i, boundaryImage a ⊆ avoid i
  disjoint : Pairwise fun i j => Disjoint (avoid i)ᶜ (avoid j)ᶜ
  cut : ∀ i, (g.part i).Removal (Z := X) (b i) (boundaryImage a ∪ rest (boundaryComponentImage b) i) (avoid i)

namespace Removals
variable (m : g.Removals a b)

abbrev inner (i : D.Index) := (m.cut i).core
abbrev band (i : D.Index) := spatialImage (m.cut i).right
abbrev cutImage (i : D.Index) := spatialImage (X := onSet X.ambient (m.inner i)) (m.cut i).cutBoundary
abbrev kept := core X.carrier m.inner
abbrev region := onSet X.ambient m.kept

theorem band_open (i : D.Index) : m.band i ⊆ (m.avoid i)ᶜ :=
  fun _ hx hy => disjoint_left.mp (m.cut i).away hy hx

theorem old_in_band (i : D.Index) : boundaryComponentImage b i ⊆ m.band i := by
  rintro _ ⟨x,rfl⟩
  refine ⟨point (g.part i).outgoingMap x,?_⟩
  exact congrArg Subtype.val ((point_comp _ _ x).symm.trans
    (congrArg (fun f => point f x) (m.cut i).recovers))

theorem cuts : Cuts X.carrier (boundaryImage a) m.inner m.band m.cutImage where
  compact := m.boundaryIdentifications.compact
  cores i := (m.cut i).compact
  bands i := spatialImage_compact (g.part i).compact _
  cover i := (m.cut i).cover
  meet i := (m.cut i).meet
  outgoing i := subset_union_right.trans (m.cut i).boundary.ge
  incoming := subset_union_left.trans m.boundaryIdentifications.boundary.ge
  old := m.boundaryIdentifications.boundary.le.trans (union_subset_union_right _ (iUnion_mono m.old_in_band))
  away i := (m.cut i).away.mono_left (m.avoids i)
  separate := fun i j e => (m.disjoint e).mono (m.band_open i) (m.band_open j)

theorem kept_sub : m.kept ⊆ X.carrier := inter_subset_left
theorem kept_inner (i : D.Index) : m.kept ⊆ m.inner i := fun _ h => mem_iInter.mp h.2 i

def left : germOf m.region ⟶ germOf X := sub X.ambient m.kept_sub
def right : germOf g.parts.apex ⟶ germOf X := g.parts.desc fun i => (m.cut i).right

theorem point_right (i : D.Index) (x : (g.part i).region.carrier) :
    point m.right (point (g.parts.leg i) x) = point (m.cut i).right x :=
  g.parts.point_desc (T := X) (fun j => (m.cut j).right) i x

theorem inj_right : Function.Injective (point m.right) := by
  apply g.parts.desc_inj _ (fun i => (m.cut i).injective)
  intro i j x y h
  by_contra e
  exact disjoint_left.mp (m.cuts.separate e) ⟨x,congrArg Subtype.val h⟩ ⟨y,rfl⟩

end Removals
end ComponentSelfBordisms
end Wormholes.Source.SmoothStack.GermRep.Bordism
