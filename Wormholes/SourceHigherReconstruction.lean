module

public import Wormholes.SourceHigherAxioms
public import Wormholes.SourceGeometricTheorem

/-!
# From 𝓧 and ζ to the reconstruction theorem

A spatial manifold B (§§3.1–3.2.1)
includes a germ of spacetime and an arrow of time. Its Hermitian
structure ρ_B identifies it with B̄^∨. The morphisms between these
pairs are the unitary isomorphisms. A bordism has separate incoming
and outgoing boundary identifications, see `Region` in SourceHigherRegions.

`geometry.closed` passes from (M,x) to the corresponding closed bordism.
`closed_iff` identifies equality with 𝓧-isomorphism. `partition_apply`
proves that the induced partition function takes the original value
ζ(M,x). `thermal` proves continuity of the ordinary thermal trace
as a class of closed 𝓧-manifolds before evaluating ζ.

`via_baby_universe` applies the reconstruction through the baby
universe category to this very bordism category. The hypotheses
include neither a QFT nor a category supplied by the caller.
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

universe uState uOtherState uSum
variable {X} {boundaryModel : Set ModelSpace} {topologies :
  SourceTopology.{uManifold,uVector,uModel,uSource,uBoundary} X}
open UnitaryStructure.Translations


/-- The geometric choices for 𝓧. Here `boundaryModel` is the local
model for a manifold with boundary, the standard half-space at Theorem 1.1. -/
structure UnitaryGeometry (boundaryModel : Set ModelSpace) (topologies :
    SourceTopology.{uManifold,uVector,uModel,uSource,uBoundary} X) where
  /-- Conjugation, the admissible ρ_B fixing B pointwise, and
  naturality of θ across every bordism (3.23)–(3.24). -/
  unitary : UnitaryStructure.{uManifold,uVector,uModel,uSource,uSource,uBoundary} X.pathGroupoids boundaryModel
  /-- Represent the infinitesimal symmetry of §3.2.1 by local
  𝓧-preserving translations. Reflection reverses the parameter and
  conjugation preserves it. -/
  translations : unitary.Translations
  /-- Require the germs of the translations to vary continuously
  near zero into each fixed ambient 𝓧-manifold. This is a geometric
  compatibility condition on the choice of symmetry. -/
  continuous : translations.ContinuousTranslations topologies.toVariation.maps

namespace UnitaryGeometry

variable (geometry : UnitaryGeometry boundaryModel topologies) [LocallyCompactSpace ModelSpace]
local notation "Bord" => geometry.unitary.category
local notation "cylinders" => geometry.translations.cylinders
local notation "𝒞" => geometry.unitary.category.bordisms

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

abbrev Axioms (ζ : X.Closed → ℂ) := HigherSheaf.Axioms topologies.toVariation geometry.unitary ζ

abbrev Boundaries := geometry.unitary.Boundaries
abbrev Bordism := geometry.unitary.Bordism

def closed (n : X.Closed) : (Bord).Closed :=
  ofPresentation geometry.unitary.reverses (X.presentation n)

theorem closed_eq (n : X.Closed) :
    geometry.unitary.closed (geometry.closed n) = X.classOf n.1 n.2 :=
  geometry.unitary.closed_presentation (X.presentation n)

theorem closed_surjective : Function.Surjective geometry.closed := by
  intro a
  obtain ⟨n,e⟩ := X.pathGroupoids.exists_presentation (geometry.unitary.closed a)
  exact ⟨X.presentation.symm n,geometry.unitary.closed.injective
    ((geometry.unitary.closed_presentation n).trans e)⟩

theorem closed_iff (m n : X.Closed) :
    geometry.closed m = geometry.closed n ↔
      ∃ f : m.1.val ≅ n.1.val, Joined m.2 (X.pull f.hom n.2) := by
  rw [← geometry.unitary.closed.injective.eq_iff,geometry.closed_eq,geometry.closed_eq,X.classOf_eq]

abbrev topology := geometry.unitary.closedTopology topologies.toVariation.structureTopology

/-- Continuity of β ↦ tr_Bord C_B(β) for β > 0. The proof uses
`topologies.descent` and `geometry.continuous`, independently of the axioms on ζ. -/
theorem thermal :
    letI := geometry.topology
    (cylinders).Thermal :=
  UnitaryStructure.Translations.thermal topologies.descent geometry.continuous

variable {ζ : X.Closed → ℂ} (hζ : geometry.Axioms ζ)

abbrev partition :
    letI := geometry.topology
    PartitionFunction (𝒞).reflection := by
  letI := geometry.topology
  exact hζ.descends.categorical.partition

theorem partition_apply (n : X.Closed) :
    letI := geometry.topology
    (geometry.partition hζ).ζ (geometry.closed n) = ζ n :=
  partition_apply_original hζ.descends (X.presentation n)

/-- The W*-Cauchy completion of the regular double commutant. -/
abbrev BabyUniverse :=
  letI := geometry.topology
  (cylinders).BabyUniverse.{uSum} geometry.thermal (geometry.partition hζ)

/-- A unitary functorial QFT with partition function ζ as in
Definition 4.6. For `𝒵 : geometry.QFT hζ` the field `𝒵.evolution.nondegenerate`
is the strong limit (4.8). -/
abbrev QFT :=
  letI := geometry.topology
  (cylinders).Theory.{uState} geometry.thermal (geometry.partition hζ)

theorem via_baby_universe :
    letI := geometry.topology
    (cylinders).Realization.{uState,uSum} geometry.thermal (geometry.partition hζ) ∧
      (cylinders).Reconstruction.{uState,uOtherState} geometry.thermal (geometry.partition hζ) :=
  reconstruction topologies.descent geometry.continuous hζ.descends

theorem closed_value (𝒵 : geometry.QFT.{_,_,_,_,_,uState} hζ) (n : X.Closed) :
    letI := geometry.topology
    𝒵.evolution.emptyUnitary (𝒵.evolution.op ((Bord).asArrow (geometry.closed n)) 𝒵.evolution.one) = ζ n := by
  let _ := geometry.topology
  exact (Bordisms.Diagrams.closed_value 𝒵 (geometry.closed n)).trans (geometry.partition_apply hζ n)

end UnitaryGeometry
end Wormholes.Source.HigherSheaf
