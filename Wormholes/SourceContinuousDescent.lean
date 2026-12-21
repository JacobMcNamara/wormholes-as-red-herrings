module

public import Wormholes.SourceAtlasComparison

/-!
# The continuity of gluing used in Proposition B.4

Fix a finite compact cover of K as in SourceCompactCover, the
ambient 𝓧-manifolds of its pieces and the domain germs on their
overlaps. Vary the embeddings of the compact sets and the pairs of
maps of germs on the overlaps. The incidence maps stay fixed.
Only data realized by a global 𝓧-manifold over K are used. This is
the meaning of `EffectiveAtlas`.

The topology on these data is induced from the compact-open
coordinates and the germ topologies, with the product topology.
The target is the space of 𝓧-manifolds on K up to 𝓧-isomorphism
over K, with the topology in SourceChartedStructures.

`ContinuousDescent` assumes continuity in the local-to-global
direction. Uniqueness of the global class is proved separately.
This assumption makes explicit the compatibility of the chosen
topology with gluing used in Appendix B. It involves neither time
translations nor ζ. See `RegionFamily.continuous_of_descent` for the
application to gluing, and `continuous_thermalClass` for the thermal trace.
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


namespace CompactDiagram

variable {ι κ : Type w} {D : CompactDiagram sources ι κ} {N : ι → sources.XManifold} {R : sources.XManifold}
  {K : Type u} [TopologicalSpace K]


open XLocalDiffeomorphTopology

abbrev Coordinates (D : CompactDiagram sources ι κ) (N : ι → sources.XManifold) (R : sources.XManifold) :=
  ((∀ i, C(D.patch i,(N i).base.space)) × C(D.base,R.base.space)) ×
  ((∀ j, GermInto (D.overlap j) (N (D.patchOf j))) × (∀ j, GermInto (D.overlap j) R))

def Atlas.coords (a : D.Atlas N R) : D.Coordinates N R :=
  ((fun i => ⟨fun x => (a.first i x).val,
    continuous_subtype_val.comp (a.first i).continuous⟩,
    ⟨fun y => (a.second y).val,continuous_subtype_val.comp a.second.continuous⟩),
   (fun j => a.fstMap j ≫ sub _ (subset_univ _),
    fun j => a.sndMap j ≫ sub _ (subset_univ _)))

/-- Restrict to the atlases for which a global realization exists.
No continuously varying choice of realizations is required. -/
def EffectiveAtlas (c : D.Cover K) (N : ι → sources.XManifold) (R : sources.XManifold) :=
  {a : D.Atlas N R // ∃ m, Nonempty (a.Lift c m)}

namespace EffectiveAtlas

variable {c : D.Cover K}

@[instance_reducible] def topology (mapTopology : sources.XLocalDiffeomorphTopology)
    (c : D.Cover K) (N : ι → sources.XManifold) (R : sources.XManifold) :
    TopologicalSpace (EffectiveAtlas c N R) :=
  letI := mapTopology.onGerms
  TopologicalSpace.induced (fun a : EffectiveAtlas c N R => a.val.coords) inferInstance

/-- The 𝓧-isomorphism class over K of any global realization.
`descend_eq` proves independence of that choice for a finite cover. -/
def descend (a : EffectiveAtlas c N R) : XManifoldOn.Class sources K := a.property.choose.project

theorem descend_eq [Finite ι] [Finite κ] (a : EffectiveAtlas c N R)
    {m : XManifoldOn sources K} (e : a.val.Lift c m) : a.descend = m.project :=
  a.property.choose_spec.some.project_eq e

/-- Test a family of effective data by joint continuity on each
compact piece and continuity in both germ spaces at every overlap. -/
theorem continuous_of_coordinates {Y : Type*} [TopologicalSpace Y] (mapTopology :
    sources.XLocalDiffeomorphTopology)
    (f : Y → EffectiveAtlas c N R)
    (h₁ : ∀ i, Continuous (fun z : Y × D.patch i => ((f z.1).val.first i z.2).val))
    (h₂ : Continuous (fun z : Y × D.base => ((f z.1).val.second z.2).val))
    (h₃ : ∀ j, Continuous[inferInstance,mapTopology.onGerms (D.overlap j) (N (D.patchOf j))]
      (fun y => (f y).val.fstMap j ≫ sub _ (subset_univ _)))
    (h₄ : ∀ j, Continuous[inferInstance,mapTopology.onGerms (D.overlap j) R]
      (fun y => (f y).val.sndMap j ≫ sub _ (subset_univ _))) :
    Continuous[inferInstance,topology mapTopology c N R] f := by
  let _ := mapTopology.onGerms
  rw [topology,continuous_induced_rng]
  exact ((continuous_pi fun i =>
    ContinuousMap.continuous_of_continuous_uncurry _ (h₁ i)).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ h₂)).prodMk
        ((continuous_pi h₃).prodMk (continuous_pi h₄))

end EffectiveAtlas
end CompactDiagram

open CompactDiagram

/-- Continuity of the map taking effective local data to the
global class, for each fixed compact Hausdorff K and cover.
This is the condition `SourceTopology.descent` in Theorem 1.1. -/
def XStructureTopology.ContinuousDescent (structureTopology : sources.XStructureTopology) (mapTopology :
    sources.XLocalDiffeomorphTopology) : Prop :=
  ∀ {ι κ : Type w} [Finite ι] [Finite κ] {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {D : CompactDiagram sources ι κ} (c : D.Cover K)
    (N : ι → sources.XManifold) (R : sources.XManifold),
    Continuous[EffectiveAtlas.topology mapTopology c N R,XManifoldOn.topology structureTopology K]
      EffectiveAtlas.descend

end Wormholes.Source.SmoothStack
