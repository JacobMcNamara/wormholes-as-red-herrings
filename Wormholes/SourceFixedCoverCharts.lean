module

public import Wormholes.SourceRegionFamily
public import Wormholes.SourceContinuousDescent
public import Wormholes.SourceGermFamilyEmbedded

/-!
# Keeping the compact cover fixed while the charts vary

To glue the family of regions to a fixed complement y, identify the
points of each varying region with a fixed compact space. Require
the maps of boundary points into these parameter spaces to be
independent of t. These conditions fix the diagram of compact sets.

The ambient 𝓧-manifolds and the domain germs are fixed. On the side
of y the map `incoming` is also fixed. On the other side the point
coordinates and the maps of germs can depend on t. `atlas` records
the data at one parameter value.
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


/-- A fixed compact domain per component and fixed boundary points
in these domains. The homeomorphisms `coord` only identify points. -/
structure FixedParameters where
  domain : r.Index → CompHaus.{u}
  coord : ∀ i t, domain i ≃ₜ r.region i t
  continuous : ∀ i, Continuous (fun x : I × domain i => (coord i x.1 x.2).val)
  boundaryPoints : ∀ j, C((r.overlap j).carrier,domain (r.piece j))
  boundaryPoints_eq : ∀ j t x, point (r.boundaryMaps j t) x = coord (r.piece j) t (boundaryPoints j x)

def incoming (j : κ) : germOf (r.overlap j) ⟶ germOf y.region :=
  (r.change j).inv ≫ boundaryUnion.leg j ≫ y.boundaryMap

theorem incoming_inj (j : κ) : Function.Injective (point (r.incoming boundaryUnion y j)) := by
  intro x z e
  simp only [incoming,point_comp] at e
  exact (homeomorph (r.change j)).symm.injective (boundaryUnion.leg_injective j (y.injective e))

theorem incoming_index {j k : κ} (x : (r.overlap j).carrier) (z : (r.overlap k).carrier)
    (e : point (r.incoming boundaryUnion y j) x = point (r.incoming boundaryUnion y k) z) : j = k := by
  simp only [incoming,point_comp] at e
  by_contra h
  exact Set.disjoint_left.mp (boundaryUnion.leg_range_disjoint h) ⟨_,y.injective e⟩ ⟨_,rfl⟩

theorem incoming_cover (z : boundaryUnion.apex.germRep.carrier) :
    ∃ j x, point (r.incoming boundaryUnion y j) x = point y.boundaryMap z := by
  obtain ⟨j,x,rfl⟩ := boundaryUnion.cover z
  refine ⟨j,point (r.change j).hom x,?_⟩
  rw [incoming,← point_comp,← Category.assoc,Iso.hom_inv_id,Category.id_comp,point_comp]

theorem compact_overlap (j : κ) : IsCompact (r.overlap j).carrier :=
  let _ := isCompact_iff_compactSpace.mp (D j).compact
  isCompact_iff_compactSpace.mpr (homeomorph (r.change j)).compactSpace

variable {r} (p : r.FixedParameters)

def FixedParameters.diagram : CompactDiagram sources r.Index κ where
  patch := p.domain
  base :=
    let _ := isCompact_iff_compactSpace.mp y.compact
    CompHaus.of y.region.carrier
  overlap := r.overlap
  compact := r.compact_overlap
  patchOf := r.piece
  intoPatch := p.boundaryPoints
  intoBase j := ⟨point (r.incoming boundaryUnion y j),point_continuous _⟩
  inj := r.incoming_inj boundaryUnion y
  disjoint := r.incoming_index boundaryUnion y

def FixedParameters.atlas (t : I) : (p.diagram boundaryUnion y).Atlas r.ambient y.region.ambient where
  patchSet i := r.region i t
  baseSet := y.region.carrier
  first i := p.coord i t
  second := Homeomorph.refl _
  fstMap j := r.boundaryMaps j t
  sndMap := r.incoming boundaryUnion y
  fst_val j := p.boundaryPoints_eq j t
  snd_val _ _ := rfl

end RegionFamily
end Wormholes.Source.SmoothStack
