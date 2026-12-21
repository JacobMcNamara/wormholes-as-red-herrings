module

public import Wormholes.SourceGermTopology
public import Wormholes.SourcePieces
public import Wormholes.SourceGermSlice

/-!
# Varying compact regions inside fixed 𝓧-manifolds

For each index i, fix an ambient 𝓧-manifold Nᵢ. The compact subset
Kᵢ(t) ⊆ Nᵢ varies with t. It is the image of a fixed compact space
under a continuously varying embedding. For each boundary component
also fix a domain germ. Its map into Nᵢ varies continuously, including
the identification of 𝓧-structures. The ambient structures stay fixed.

`ContinuityWithFixedComplement` is a separate sufficient condition
for continuity of a gluing. The proof of Theorem 1.1 uses
`ContinuousDescent` and explicitly exhibited `FixedParameters`
instead. See SourceContinuityOfGluing and SourceThermal.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
open GermRep Set TopologicalSpace GeometricAmplitude
open scoped Topology
variable {S X : sources.GermRep} {N : sources.XManifold}

local notation "germOf" => Functor.obj (germs sources)

open XLocalDiffeomorphTopology

/-- Images of continuously parametrized compact embeddings. -/
def ContinuousParametrization {I : Set ℝ} (N : sources.XManifold) (K : I → Set N.base.space) : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
    (f : I → Y → N.base.space), Continuous (fun z : I × Y => f z.1 z.2) ∧
    ∀ t, Function.Injective (f t) ∧ range (f t) = K t

universe w
variable {κ : Type w} {D : κ → CoorientedGermRep sources} {mapTopology : sources.XLocalDiffeomorphTopology}
  {I : Set ℝ}

/-- A family of compact regions with maps from prescribed boundary
germs. The fixed isomorphisms `change` allow for independent choices
of charts on these germs. They may reverse the arrow of time. -/
structure RegionFamily (mapTopology : sources.XLocalDiffeomorphTopology) (I : Set ℝ) (D : κ →
    CoorientedGermRep sources) where
  Index : Type w
  [finite : Finite Index]
  ambient : Index → sources.XManifold
  region : ∀ i, I → Set (ambient i).base.space
  parametrization : ∀ i, ContinuousParametrization (ambient i) (region i)
  parts : ∀ t, Pieces (fun i => onSet (ambient i) (region i t))
  piece : κ → Index
  overlap : κ → sources.GermRep
  change : ∀ j, germOf (D j).germRep ≅ germOf (overlap j)
  boundaryMaps : ∀ j t, germOf (overlap j) ⟶ germOf (onSet (ambient (piece j)) (region (piece j) t))
  varies : ∀ j, Continuous[inferInstance,mapTopology.onGerms (overlap j) (ambient (piece j))]
    (fun t => boundaryMaps j t ≫ sub (ambient (piece j)) (subset_univ _))

namespace RegionFamily

variable (r : RegionFamily mapTopology I D) (boundaryUnion : BoundaryUnion D)

def map (t : I) (j : κ) : germOf (D j).germRep ⟶ germOf (r.parts t).apex :=
  (r.change j).hom ≫ r.boundaryMaps j t ≫ (r.parts t).leg (r.piece j)

def boundaryMap (t : I) : germOf boundaryUnion.apex.germRep ⟶ germOf (r.parts t).apex := boundaryUnion.desc
    (r.map t)

/-- The maps together identify the domain components, without
repetitions, with the entire boundary for each t. -/
structure ParametrizesBoundary : Prop where
  injective : ∀ t, Function.Injective (point (r.boundaryMap boundaryUnion t))
  boundary : ∀ t, spatialImage (r.boundaryMap boundaryUnion t) = frontier (r.parts t).apex.carrier

def withBoundaryMap (h : r.ParametrizesBoundary boundaryUnion) (t : I) :
    RegionWithBoundaryMap boundaryUnion.apex.germRep :=
  ⟨(r.parts t).apex,(r.parts t).compact,r.boundaryMap boundaryUnion t,h.injective t,h.boundary t⟩

end RegionFamily

/-- Geometric continuity with a fixed complementary region. The
test uses only smooth compact regions with the given boundary model
and a finite family of smooth cooriented hypersurfaces. -/
def XStructureTopology.ContinuityWithFixedComplement (structureTopology : sources.XStructureTopology)
    (mapTopology : sources.XLocalDiffeomorphTopology) (boundaryModel : Set ModelSpace) : Prop :=
  letI := structureTopology.onStructures
  letI := finalTopology sources.classOf
  ∀ {I : Set ℝ} {κ : Type w} [Finite κ] {D : κ → Slice sources boundaryModel}
    (boundaryUnion : BoundaryUnion (fun i => (D i).toCoorientedGermRep))
    (r : RegionFamily mapTopology I (fun i => (D i).toCoorientedGermRep))
      (_ : r.ParametrizesBoundary boundaryUnion)
    (_ : ∀ t, BoundaryModel smoothModel boundaryModel (r.parts t).apex.carrier)
    (y : RegionWithBoundaryMap boundaryUnion.apex.germRep) (_ : BoundaryModel smoothModel boundaryModel
      y.region.carrier)
    (c : I → sources.ClosedIsoClass), (∀ t, GluedClass (r.boundaryMap boundaryUnion t) y.boundaryMap (c t)) →
      Continuous c

/-- Joint continuity of gluing is sufficient if all the families
under consideration are continuous in the chosen topology. -/
theorem XStructureTopology.ContinuityWithFixedComplement.of_joint {structureTopology :
    sources.XStructureTopology} {boundaryModel : Set ModelSpace} (L : GluingTopology structureTopology)
    (h : letI := L.onRegions
      ∀ {I : Set ℝ} {κ : Type w} [Finite κ] {D : κ → Slice sources boundaryModel}
        (boundaryUnion : BoundaryUnion (fun i => (D i).toCoorientedGermRep))
        (r : RegionFamily mapTopology I (fun i => (D i).toCoorientedGermRep))
          (k : r.ParametrizesBoundary boundaryUnion)
        (_ : ∀ t, BoundaryModel smoothModel boundaryModel (r.parts t).apex.carrier),
          Continuous (fun t => (r.withBoundaryMap boundaryUnion k t).ofRegion)) :
    structureTopology.ContinuityWithFixedComplement.{u,v,h,v',u',w} mapTopology boundaryModel := by
  let _ := L.onRegions
  intro I κ _ D boundaryUnion r k smooth y _ c hc
  exact L.glue_family boundaryUnion.apex.compact _ (fun _ => y.ofRegion) c (h (D := D) boundaryUnion r k smooth)
    continuous_const hc

end Wormholes.Source.SmoothStack
