module

public import Wormholes.SourceFixedCoverCharts

/-!
# Realizing the same compact cover for each gluing

For each t choose a representative of the closed 𝓧-manifold obtained
by gluing the region at t to the fixed complement. Its points realize
the cover specified by `FixedParameters`. The theorem `comm` checks
agreement as maps of germs, including the 𝓧-identifications.
Representatives for different t can be chosen independently.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ
open GermRep Set TopologicalSpace GeometricAmplitude
open scoped Topology

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

local notation "germOf" => Functor.obj (germs sources)


namespace RegionFamily

variable {κ : Type w} {D : κ → CoorientedGermRep sources} {mapTopology : sources.XLocalDiffeomorphTopology}
  {I : Set ℝ}
  (r : RegionFamily mapTopology I D) (boundaryUnion : BoundaryUnion D)
    (y : RegionWithBoundaryMap boundaryUnion.apex.germRep)
open CompactDiagram


/-- A representative of the gluing at t with the two inclusions
and an 𝓧-isomorphism of its germ to the closed manifold `data`. -/
structure GluingRepresentative (t : I) where
  total : sources.GermRep
  varyingInclusion : germOf (r.parts t).apex ⟶ germOf total
  fixedInclusion : germOf y.region ⟶ germOf total
  glued : GluedRegions (r.boundaryMap boundaryUnion t) y.boundaryMap varyingInclusion fixedInclusion
  data : sources.ClosedXManifold
  whole : germOf total ≅ germOf (closedGermRep data)

variable {r boundaryUnion y} {t : I}

theorem representative_of_glued {closedClass : sources.ClosedIsoClass}
    (h : GluedClass (r.boundaryMap boundaryUnion t) y.boundaryMap closedClass) :
    ∃ u : r.GluingRepresentative boundaryUnion y t, sources.classOf u.data.1 u.data.2 = closedClass := by
  obtain ⟨T,l,b,h,n,⟨e⟩,rfl⟩ := h
  exact ⟨⟨T,l,b,h,n,e⟩,rfl⟩

namespace GluingRepresentative

variable (u : r.GluingRepresentative boundaryUnion y t) (p : r.FixedParameters)

def leg (i : r.Index) : germOf (onSet (r.ambient i) (r.region i t)) ⟶ germOf u.total :=
  (r.parts t).leg i ≫ u.varyingInclusion

theorem comm (j : κ) : r.boundaryMaps j t ≫ u.leg (r.piece j) = r.incoming boundaryUnion y j ≫
    u.fixedInclusion := by
  have e := congrArg (boundaryUnion.leg j ≫ ·) u.glued.gluingSquare.commutes
  rw [boundaryMap,← Category.assoc,boundaryUnion.leg_desc,map,Category.assoc,Category.assoc] at e
  rw [leg,incoming,Category.assoc,Category.assoc,← e,Iso.inv_hom_id_assoc]

def cover : (p.diagram boundaryUnion y).Cover u.total.carrier where
  left i := ⟨point (u.leg i) ∘ p.coord i t,
    (point_continuous _).comp (p.coord i t).continuous⟩
  right := ⟨point u.fixedInclusion,point_continuous _⟩
  left_inj i := by
    intro x z h
    change point (u.leg i) (p.coord i t x) = point (u.leg i) (p.coord i t z) at h
    rw [leg,point_comp,point_comp] at h
    exact (p.coord i t).injective ((r.parts t).inj i (u.glued.left h))
  right_inj := u.glued.right
  index := by
    intro i k x z e
    change point (u.leg i) (p.coord i t x) = point (u.leg k) (p.coord k t z) at e
    rw [leg,leg,point_comp,point_comp] at e
    exact (r.parts t).index _ _ (u.glued.left e)
  agrees j x := by
    change point (u.leg (r.piece j)) (p.coord _ t (p.boundaryPoints j x)) =
      point u.fixedInclusion (point (r.incoming boundaryUnion y j) x)
    erw [← p.boundaryPoints_eq j t x,← point_comp,u.comm,point_comp]
  covers k := by
    rcases u.glued.cover k with ⟨x,rfl⟩|⟨y,rfl⟩
    · obtain ⟨i,x,rfl⟩ := (r.parts t).cover x
      obtain ⟨x,rfl⟩ := (p.coord i t).surjective x
      exact Or.inl ⟨i,x,point_comp _ _ _⟩
    · exact Or.inr ⟨y,rfl⟩
  exact_on_overlap i x z e := by
    change point (u.leg i) (p.coord i t x) = point u.fixedInclusion z at e
    rw [leg,point_comp] at e
    obtain ⟨s,_,hs⟩ := u.glued.meet _ _ e
    obtain ⟨j,w,h⟩ := r.incoming_cover boundaryUnion y s
    exact ⟨j,w,h.trans hs⟩

theorem compact : IsCompact u.total.carrier :=
  let _ := isCompact_iff_compactSpace.mp (fullGerm_compact u.data)
  isCompact_iff_compactSpace.mpr (homeomorph u.whole.symm).compactSpace

end GluingRepresentative
end RegionFamily
end Wormholes.Source.SmoothStack
