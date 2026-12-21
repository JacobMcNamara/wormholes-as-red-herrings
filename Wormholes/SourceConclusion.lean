module

public import Wormholes.SourceRelabeledCylinder
public import Wormholes.SourceBoundaryGermLimit
public import Wormholes.BordismConsequences
public import Wormholes.BordismBabyUniverseLaws

/-!
# The three parts of Theorem 1.1

For `𝒵 : geometry.QFT hζ` write ℋ̃[𝒵] B for the full Hilbert space ℋ̃_B.
A preparation is a compact Euclidean 𝓧-manifold M with boundary B
and the given boundary identification. It gives the vector M̂(1) under ℋ̃_∅ ≃ ℂ.
The range of `prepared` is unchanged on passing to 𝓧-isomorphism
classes of these manifolds (`range_prepared`).

The group G in part (c) is `𝒵.Aut`, the group of all unitary
automorphisms of 𝒵 under which the sources are neutral.
The same group element acts on every connected component of B.

The first two fields of `Conclusion` record the construction through
the baby universe category. The next three are Theorem 1.1(a)–(c).
The remaining fields concern spin–statistics and 𝒯̂, reconstruction of
the symmetry group, and two further results for cylinders with one
boundary identified by a unitary isomorphism u. As t ↓ 0 the boundary
identifications recover u as a map of germs. Non-degeneracy (4.8)
implies strong convergence of the operators to û.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.HigherSheaf

open CategoryTheory Opposite
open Wormholes.Spatial.Germ
open Coherent
open scoped unitInterval


universe uManifold uVector uModel uSource
variable {VectorSpace : Type uVector} {ModelSpace : Type uModel} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

universe uBoundary
open TopologicalSpace SmoothStack SmoothStack.GermRep SmoothStack.GermRep.Bordism
variable (X : HigherSheaf.{uManifold,uVector,uModel,uSource} smoothModel)

universe uState uOtherState uSum uTarget uMorphism
variable {X} {boundaryModel : Set ModelSpace} {topologies :
  SourceTopology.{uManifold,uVector,uModel,uSource,uBoundary} X}
open UnitaryStructure.Translations
open Wormholes.Spatial Outward


namespace UnitaryGeometry

variable (geometry : UnitaryGeometry boundaryModel topologies) [LocallyCompactSpace ModelSpace]
local notation "Bord" => geometry.unitary.category
local notation "cylinders" => geometry.translations.cylinders
local notation "ℋ̃[" 𝒵 "]" => TracePairingData.EuclideanEvolution.stateSpace
  (TracePairingData.FunctorialQFT.evolution 𝒵)
local notation "∅" => geometry.unitary.empty

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000


open UnitaryBordism.Cylinders

variable {ζ : X.Closed → ℂ} (hζ : geometry.Axioms ζ)

/-- The universe of Hilbert spaces in the existence assertion. -/
abbrev Theory := geometry.QFT.{_,_,_,_,_,max (uManifold+1) uModel uSource (uBoundary+1)} hζ

/-- The state M̂(1) ∈ ℋ̃_B prepared by a Euclidean 𝓧-manifold M with
boundary B. `geometry.prepare` sends M to its 𝓧-isomorphism class relative
to the boundary, a morphism ∅ ⟶ B.
`𝒵.evolution.one` denotes 1 under the identification at ∅ in (4.9). -/
def prepared (𝒵 : geometry.QFT.{_,_,_,_,_,uState} hζ) (B : geometry.Boundaries) :
    letI := geometry.topology
    geometry.Preparation B → ℋ̃[𝒵] B := by
  let _ := geometry.topology
  exact fun M => 𝒵.evolution.op (geometry.prepare M) 𝒵.evolution.one

theorem range_prepared (𝒵 : geometry.QFT.{_,_,_,_,_,uState} hζ) (B : geometry.Boundaries) :
    letI := geometry.topology
    Set.range (geometry.prepared hζ 𝒵 B) = Set.range
      (fun bordism : geometry.Bordism ∅ B => 𝒵.evolution.op bordism 𝒵.evolution.one) := by
  let _ := geometry.topology
  ext x
  constructor
  · rintro ⟨M,rfl⟩
    exact ⟨geometry.prepare M,rfl⟩
  · rintro ⟨bordism,rfl⟩
    obtain ⟨M,rfl⟩ := geometry.prepare_onto B bordism
    exact ⟨M,rfl⟩

/-- Theorem 1.1(c). `FullGroup` states compactness, the Hausdorff
property, continuity and maximality. The equality is the equality of
the closed complex span of prepared states with ℋ̃_B^G for every B. -/
def Invariants (𝒵 : geometry.QFT.{_,_,_,_,_,uState} hζ) : Prop :=
  letI := geometry.topology
  FullGroup 𝒵 ∧ ∀ B : geometry.Boundaries,
    (Submodule.span ℂ (Set.range (geometry.prepared hζ 𝒵 B))).topologicalClosure =
      fixedSubspace (𝒵.action B)

theorem invariants_of_reconstruction
    (reconstruction : letI := geometry.topology
         (cylinders).Reconstruction.{uState,uOtherState} geometry.thermal (geometry.partition hζ))
    (𝒵 : geometry.QFT.{_,_,_,_,_,uState} hζ) : geometry.Invariants hζ 𝒵 := by
  let _ := geometry.topology
  exact reconstruction.invariants_on (F := geometry.Preparation) (fun _ =>
    geometry.prepare) geometry.prepare_onto 𝒵

/-- Theorem 1.1, its construction through the baby universe
category and the additional properties proved along the way. -/
structure Conclusion : Prop where
  /-- The baby universe category of §7, including its universal
  property and both pivotal structures on the finite part. -/
  baby_universe :
    letI := geometry.topology
    (cylinders).BabyUniverseLaws.{uSum,uTarget,uMorphism} geometry.thermal (geometry.partition hζ)
  /-- The fiber functor on this category recovers a QFT on the
  given bordisms and every such QFT up to unitary isomorphism. -/
  realization :
    letI := geometry.topology
    (cylinders).Realization.{uState,uSum} geometry.thermal (geometry.partition hζ)
  /-- (a) A unitary functorial QFT with value ζ(M) on every closed
  𝓧-manifold M. `emptyUnitary` identifies the space on ∅ with ℂ. -/
  existence :
    letI := geometry.topology
    ∃ 𝒵 : geometry.Theory hζ, CanonicalLaws 𝒵 ∧
      ∀ M : X.Closed, 𝒵.evolution.emptyUnitary (𝒵.evolution.op ((Bord).asArrow (geometry.closed M))
        𝒵.evolution.one) = ζ M
  /-- (b) A unitary isomorphism of the two QFTs. Its components
  also intertwine the antiunitaries 𝒯̂ of (4.11). -/
  uniqueness :
    letI := geometry.topology
    ∀ (𝒵₁ : geometry.QFT.{_,_,_,_,_,uState} hζ)
      (𝒵₂ : geometry.QFT.{_,_,_,_,_,uOtherState} hζ),
      ∃ g : 𝒵₁.Iso 𝒵₂, ∀ B (x : ℋ̃[𝒵₁] B),
        g.val (geometry.unitary.conjugate B) (𝒯 𝒵₁ B x) = 𝒯 𝒵₂ B (g.val B x)
  /-- (c) Prepared states span the invariant subspace after
  closure, for any such QFT and any spatial 𝓧-manifold. -/
  invariance : ∀ 𝒵 : geometry.QFT.{_,_,_,_,_,uState} hζ, geometry.Invariants hζ 𝒵
  /-- Spin–statistics, the Koszul symmetry and the antiunitary 𝒯̂_B
  of (4.11), determined by (5.13) at any one β > 0. -/
  canonical :
    letI := geometry.topology
    ∀ 𝒵 : geometry.QFT.{_,_,_,_,_,uState} hζ, CanonicalLaws 𝒵
  /-- Reconstruction of the representation category of the full
  symmetry group with its central fermion parity (§9). -/
  tannaka :
    letI := geometry.topology
    ∀ 𝒵 : geometry.QFT.{_,_,_,_,_,uState} hζ, ConcreteTannaka 𝒵
  /-- As t ↓ 0 the limiting boundary identifications recover u in
  the time charts at either end. This is a statement about germs. -/
  germ_limits : ∀ {A B : geometry.Boundaries} (u : A ⟶ B),
    geometry.translations.BoundaryGermLimit topologies.toVariation.maps u
  /-- The associated operators converge strongly to û on every
  vector. This uses the non-degeneracy condition (4.8). -/
  limits :
    letI := geometry.topology
    ∀ (𝒵 : geometry.QFT.{_,_,_,_,_,uState} hζ) {A B : geometry.Boundaries} (u : A ⟶ B),
      𝒵.StrongLimit u (cylinderRelabelOutgoing (geometry := geometry) u) ∧
        𝒵.StrongLimit u (cylinderRelabelIncoming (geometry := geometry) u)

theorem theorem_1_1 : geometry.Conclusion.{uManifold,uVector,uModel,uSource,uBoundary,uState,uOtherState,uSum,uTarget,uMorphism} hζ := by
  let _ := geometry.topology
  obtain ⟨realization,reconstruction⟩ := geometry.via_baby_universe.{uManifold,uVector,uModel,uSource,uBoundary,uState,uOtherState,uSum} hζ
  refine ⟨(cylinders).babyUniverseLaws geometry.thermal _,realization,?_,reconstruction.uniqueness,
    geometry.invariants_of_reconstruction hζ reconstruction,canonicalLaws,tannaka,
    fun u => geometry.continuous.boundaryGermLimit u,
    fun 𝒵 _ _ u => ⟨tendsto_cylinderRelabelOutgoing 𝒵 u,tendsto_cylinderRelabelIncoming 𝒵 u⟩⟩
  obtain ⟨𝒵,_,_⟩ := reconstruction.existence
  exact ⟨𝒵,canonicalLaws 𝒵,geometry.closed_value hζ 𝒵⟩

end UnitaryGeometry
end Wormholes.Source.HigherSheaf
