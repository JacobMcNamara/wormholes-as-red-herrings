module

public import Wormholes.SourceCutBoundaryIdentifications

/-!
# Gluing back the cylinders recovers the original bordism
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


namespace ComponentSelfBordisms

open CollarRegions
variable {a : BoundaryMaps sliceFunctor B X} {b : BoundaryMaps sliceFunctor D X}
  {g : ComponentSelfBordisms sliceFunctor D}

namespace Removals
variable (m : g.Removals a b)

theorem attach : GluedAlongBoundary m.cutBoundary (g.incomingMap g.parts) m.left m.right := by
  refine ⟨?_,sub_injective _,m.inj_right,?_,?_⟩
  · funext i
    change m.cutBoundary i ≫ m.left = ((g.part i).incomingMap ≫ g.parts.leg i) ≫ m.right
    rw [m.agree_on_cut,Category.assoc]
    exact congrArg ((g.part i).incomingMap ≫ ·) (g.parts.leg_desc (fun j => (m.cut j).right) i).symm
  · intro x
    rcases m.cuts.cover_core x.property with hx|hx
    · exact Or.inl ⟨⟨x.val,hx⟩,Subtype.ext (point_sub m.kept_sub _)⟩
    · obtain ⟨i,y,hy⟩ := mem_iUnion.mp hx
      exact Or.inr ⟨_,(m.point_right i y).trans (Subtype.ext hy)⟩
  · intro x y e
    obtain ⟨i,z,rfl⟩ := g.parts.cover y
    have hw : x.val ∈ m.band i := by
      refine ⟨z,?_⟩
      exact (congrArg Subtype.val ((m.point_right i z).symm.trans e.symm)).trans
        (point_sub m.kept_sub x)
    have hx : x.val ∈ boundaryComponentImage m.cutBoundary i :=
      (m.image_cutBoundary i).ge ((m.cuts.meet_core i).le ⟨x.property,hw⟩)
    obtain ⟨v,hv⟩ := hx
    have he : point (m.cutBoundary i) v = x := Subtype.ext hv
    refine ⟨i,v,he,m.inj_right ?_⟩
    rw [← point_comp]
    change point (((g.part i).incomingMap ≫ g.parts.leg i) ≫ m.right) v = _
    rw [Category.assoc]
    have hr : g.parts.leg i ≫ m.right = (m.cut i).right :=
      g.parts.leg_desc (fun j => (m.cut j).right) i
    rw [hr,← m.agree_on_cut,point_comp,he,e]

theorem recovers : along (g.outgoingMap g.parts) m.right = b := by
  funext i
  change ((g.part i).outgoingMap ≫ g.parts.leg i) ≫ m.right = b i
  have hr : g.parts.leg i ≫ m.right = (m.cut i).right :=
    g.parts.leg_desc (fun j => (m.cut j).right) i
  rw [Category.assoc,hr,(m.cut i).recovers]

include m in
theorem factor [LocallyCompactSpace ModelSpace] (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
    {f : XBordism sliceFunctor hermitianData B D} (hf : RepresentsBordism forgetArrow f a b) :
    ∃ k : XBordism sliceFunctor hermitianData B D, (gluingAction o).compose (g.arrow o) k = f := by
  obtain ⟨c,hc,he⟩ := m.exists_cutBoundaryIdentifications
  obtain ⟨k,hk⟩ := exists_bordism o hc
  refine ⟨k,compose_eq o hk (g.rep o) m.attach ?_⟩
  rw [he,m.recovers]
  exact hf

end Removals
end ComponentSelfBordisms
end Wormholes.Source.SmoothStack.GermRep.Bordism
