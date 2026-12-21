module

public import Wormholes.SourceTraceComponentsVariation
public import Wormholes.SourceModuli

/-!
# Families of locally 𝓧-isomorphic closed manifolds

The 𝓧-manifolds of the charts are fixed. The transitions, including the 𝓧-isomorphisms, vary in the parameter. Closed overlap relations prevent
sudden new identifications, and compact subsets of the charts cover
the fibers locally uniformly in the parameter.

These families test compatibility of the chosen topology on 𝓧(M)
with gluing. They need not realize every variation in 𝓧(M) on a
fixed manifold M.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Filter Set TopologicalSpace GermRep GeometricAmplitude
open scoped Topology ContDiff

universe u v h u' v'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {mapTopology : sources.EnrichedXLocalDiffeomorphTopology}
    {k : ℕ∞} {S : Set ℝ}

namespace EnrichedXLocalDiffeomorphTopology

/-- The coincidence relation of two charts is closed and locally the
graph of a regular family of 𝓧-preserving changes of charts. -/
structure Overlap (mapTopology : sources.EnrichedXLocalDiffeomorphTopology) (k : ℕ∞) {X Y : sources.XManifold}
    {B : S → sources.XManifold}
    (p : ∀ s, X ⟶ B s) (q : ∀ s, Y ⟶ B s) : Prop where
  closed : IsClosed {z : S × X.base.space × Y.base.space |
    (p z.1).base z.2.1 = (q z.1).base z.2.2}
  graph : ∀ t x y, (p t).base x = (q t).base y →
    ∃ (U : Opens X.base.space) (_ : x ∈ U) (f : ℝ → (part X U ⟶ Y)),
      mapTopology.VariesAt k f t.val ∧
      (∀ᶠ s in 𝓝 t, f s.val ≫ q s = enter X U ≫ p s) ∧
      ∀ᶠ z in 𝓝 (t,x,y), (p z.1).base z.2.1 = (q z.1).base z.2.2 →
        ∀ hx : z.2.1 ∈ U, (f z.1.val).base ⟨z.2.1,hx⟩ = z.2.2

structure Charts (mapTopology : sources.EnrichedXLocalDiffeomorphTopology) (k : ℕ∞) (B : S →
    sources.XManifold) where
  Index : Type
  [finite : Finite Index]
  chartDomain : Index → sources.XManifold
  chart : ∀ i s, chartDomain i ⟶ B s
  core : ∀ t : S, ∃ K : ∀ i, Set (chartDomain i).base.space,
    (∀ i, IsCompact (K i)) ∧
      ∀ᶠ s in 𝓝 t, ∀ y : (B s).base.space, ∃ i x, x ∈ K i ∧ (chart i s).base x = y
  overlap : ∀ i j, mapTopology.Overlap k (chart i) (chart j)

attribute [instance] Charts.finite

def Charted (mapTopology : sources.EnrichedXLocalDiffeomorphTopology) (k : ℕ∞) (d : S →
    sources.ClosedIsoClass) : Prop :=
  ∃ (m : S → sources.ClosedXManifold) (_ : mapTopology.Charts k (fun s => sources.underlying (m s))),
    ∀ s, sources.classOf (m s).1 (m s).2 = d s

theorem charted_const (closedClass : sources.ClosedIsoClass) : mapTopology.Charted k (fun _ : S =>
    closedClass) := by
  obtain ⟨m,rfl⟩ := Quotient.exists_rep (s := sources.related) closedClass
  let Y := sources.underlying m
  let _ : CompactSpace Y.base.space := m.1.property
  refine ⟨fun _ => m,⟨Unit, fun _ => Y, fun _ _ => 𝟙 Y,?_,?_⟩,fun _ => rfl⟩
  · intro t
    exact ⟨fun _ => univ, fun _ => isCompact_univ,
      Eventually.of_forall fun s y => ⟨(),y,mem_univ _,rfl⟩⟩
  · intro i j
    refine ⟨isClosed_eq continuous_snd.fst continuous_snd.snd,?_⟩
    intro t x y _
    exact ⟨⊤,mem_univ _,fun _ => enter Y ⊤,VariesAt.const _,
      Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ e _ => e⟩

end EnrichedXLocalDiffeomorphTopology

/-- A sufficient compatibility condition on the given topologies on 𝓧(M).
This asks about gluing a general family of local 𝓧-manifolds. -/
def XStructureTopology.RespectsCharts (structureTopology : sources.XStructureTopology) (mapTopology :
    sources.EnrichedXLocalDiffeomorphTopology) (k : ℕ∞) : Prop :=
  letI := structureTopology.onStructures
  letI := finalTopology sources.classOf
  ∀ {S : Set ℝ} (d : S → sources.ClosedIsoClass), mapTopology.Charted k d → Continuous d

theorem XStructureTopology.RespectsCharts.continuousOn {structureTopology : sources.XStructureTopology}
    (h : structureTopology.RespectsCharts mapTopology k) {d : ℝ → sources.ClosedIsoClass}
    (hd : mapTopology.Charted k (fun s : S => d s.val)) :
    letI := structureTopology.onStructures
    letI := finalTopology sources.classOf
    ContinuousOn d S := by
  let _ := structureTopology.onStructures
  let _ := finalTopology sources.classOf
  exact continuousOn_iff_continuous_domRestrict.mpr (h _ hd)

end Wormholes.Source.SmoothStack
