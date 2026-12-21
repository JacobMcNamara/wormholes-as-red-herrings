module

public import Wormholes.SourceCylinderCuts

/-!
# Boundary identifications after cutting off the outgoing cylinders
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

namespace Removals
variable (m : g.Removals a b)

theorem lift_cutBoundary (i : D.Index) :
    ∃ f : germOf (boundaryComponents sliceFunctor D i).germRep ⟶ germOf m.region,
      f ≫ sub X.ambient (m.kept_inner i) = (m.cut i).cutBoundary := by
  have hi : m.cutImage i ⊆ m.kept := (m.cuts.meet_core i).ge.trans inter_subset_left
  exact (restrict_target (X := onSet X.ambient (m.inner i)) (m.cut i).cutBoundary (m.kept_inner i) hi).exists

def cutBoundary : BoundaryMaps sliceFunctor D m.region := fun i => (m.lift_cutBoundary i).choose

theorem lift_eq (i : D.Index) : m.cutBoundary i ≫ sub X.ambient (m.kept_inner i) = (m.cut i).cutBoundary :=
  (m.lift_cutBoundary i).choose_spec

theorem image_cutBoundary (i : D.Index) : boundaryComponentImage m.cutBoundary i = m.cutImage i :=
  spatialImage_of_sub (X := onSet X.ambient (m.inner i)) (m.kept_inner i) (m.lift_eq i)

theorem agree_on_cut (i : D.Index) : m.cutBoundary i ≫ m.left = (g.part i).incomingMap ≫ (m.cut i).right := by
  rw [← (m.cut i).agree_on_cut,← m.lift_eq i,Category.assoc]
  erw [sub_comp]
  rfl

theorem cutBoundary_embedded : Embedded m.cutBoundary := by
  constructor
  · intro i
    apply injective_factor (m.agree_on_cut i)
    intro x y e
    rw [point_comp,point_comp] at e
    exact (g.part i).incomingMap_inj ((m.cut i).injective e)
  · intro i j e
    change Disjoint (boundaryComponentImage m.cutBoundary i) (boundaryComponentImage m.cutBoundary j)
    rw [m.image_cutBoundary,m.image_cutBoundary]
    exact (m.cuts.separate e).mono (m.cuts.cutSlice_in_collar i) (m.cuts.cutSlice_in_collar j)

theorem cutBoundary_outgoing (i : D.Index) :
    OmitsSide (S := (boundaryComponents sliceFunctor D i).germRep) (X := m.region) (m.cutBoundary i)
      (boundaryComponents sliceFunctor D i).sides.future :=
  (m.cut i).outgoing.restrict_target (m.kept_inner i) (m.lift_eq i) (m.cuts.cover_rest i)
    (compact_rest m.cuts.bands i)
    ((rest_disjoint m.cuts.separate i).mono_left (m.cuts.cutSlice_in_collar i))

theorem exists_cutBoundaryIdentifications :
    ∃ c : BoundaryMaps sliceFunctor B m.region, BoundaryIdentifications c m.cutBoundary ∧ along c m.left =
      a := by
  obtain ⟨c,hc,hp,he,hl⟩ := cut_incomingBoundary m.boundaryIdentifications.incomingEmbedded
    m.boundaryIdentifications.incoming m.kept_sub
    m.cuts.cover_core (isCompact_iUnion m.cuts.bands) m.cuts.avoids
  refine ⟨c,⟨m.cuts.compact_core,hc,m.cutBoundary_embedded,hp,m.cutBoundary_outgoing,?_,?_⟩,funext hl⟩
  · have h : boundaryImage m.cutBoundary ⊆ ⋃ i, m.band i := by
      apply iUnion_mono
      intro i
      exact (m.image_cutBoundary i).le.trans (m.cuts.cutSlice_in_collar i)
    erw [he]
    exact m.cuts.avoids.mono_right h
  · have h : boundaryImage m.cutBoundary = ⋃ i, m.cutImage i := iUnion_congr m.image_cutBoundary
    erw [he,h]
    exact m.cuts.frontier_core

end Removals
end ComponentSelfBordisms
end Wormholes.Source.SmoothStack.GermRep.Bordism
