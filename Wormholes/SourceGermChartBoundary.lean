module

public import Wormholes.SourceGermSide
public import Wormholes.SourceGermSplit
public import Wormholes.GermGluingBoundaryCharts
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The half-space condition on the image of a boundary chart
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Filter Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {S X : sources.GermRep}

local notation "germOf" => Functor.obj (germs sources)

theorem OmitsSide.regular {f : germOf S ⟶ germOf X} {side : Set S.ambient.base.space} {boundaryModel :
    Set ModelSpace}
    (h : OmitsSide f side) (model : ∀ z ∈ S.carrier, BoundaryModelAt smoothModel boundaryModel sideᶜ z) :
    ∀ x ∈ spatialImage f, BoundaryModelAt smoothModel boundaryModel X.carrier x := by
  obtain ⟨D,r,hr,p,e,om⟩ := h
  rintro _ ⟨x,rfl⟩
  obtain ⟨z,hz,hrz⟩ := hr.2 x.property
  have hx : (⟨r.arrow.base z,r.valid hz⟩ : S.carrier) = x := Subtype.ext hrz
  have eq : (point f x).val = p.arrow.base z := by
    rw [← hx]
    exact congrArg Subtype.val (point_of_rep f r p e ⟨z,hz⟩)
  obtain ⟨a,ha,ea⟩ := r.arrow.base.etale z
  obtain ⟨b,hb,eb⟩ := p.arrow.base.etale z
  let g := a.symm.trans b
  have hu : a z ∈ g.source := by
    refine ⟨a.map_source ha,?_⟩
    change a.toPartialEquiv.symm (a z) ∈ b.source
    rwa [a.left_inv ha]
  have hg : g (a z) = b z := congrArg b.toFun (a.left_inv ha)
  have m := model (a z) (ea ha ▸ r.valid hz)
  change BoundaryModelAt smoothModel boundaryModel X.carrier (point f x).val
  rw [eq,eb hb,← hg]
  refine m.transport g.toOpenPartialHomeomorph hu g.contMDiffOn_toFun g.contMDiffOn_invFun ?_
  filter_upwards [g.open_source.mem_nhds hu] with y hy
  have hy₁ : y ∈ a.target := hy.1
  have hy₂ : a.toPartialEquiv.symm y ∈ b.source := hy.2
  change b (a.toPartialEquiv.symm y) ∈ X.carrier ↔ y ∉ side
  rw [← eb hy₂, om, ea (a.map_target hy₁), a.right_inv hy₁]

end Wormholes.Source.SmoothStack.GermRep
