module

public import Wormholes.BUExtendedCoherence
public import Wormholes.QFTComparison
public import Wormholes.FiberTheory

/-!
# Restricting the fiber functor of the completed baby universe category

The same tensorator solution on the simple sectors gives a symmetric
fiber functor on all supported sums and a theory on the original
bordisms. Compare these on states, including boundary isomorphisms, 1 ∈ ℂ,
parity and the completed Hilbert tensor comparison on pure tensors.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

open CategoryTheory
open scoped Classical

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000

universe w h h' u v k r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,k} Closed Obj} {bordisms : TracePairingData.{u,v,k,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (tensorators :
    symmetricLaws.TensoratorMatrices sectors)

local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "ι[" X "]" => embedding.obj d[X]
local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵obj" => extendedSpace sectors cylinders

attribute [local irreducible] embedding extendedMap extendedBoundary extendedGrade extendedPair

/-- A unitary identification with the restriction along the geometric
embedding, including the structural isomorphism for disjoint union. -/
structure FiberRestriction (𝒵₁ : FunctorialQFT.{h} boundaryOps partitionFunction) where
  val : ∀ A, 𝒵obj (embedding.{w}.obj d[A]) ≃ₗᵢ[ℂ] 𝒵₁.evolution.stateSpace A
  bordism : ∀ {A B} (f : bordisms.Hom A B) (x : 𝒵obj ι[A]),
    val B (𝒵map (embedding.map (vNOfBordism partitionFunction traceFolds f)) x) = 𝒵₁.evolution.op f (val A x)
  relabel : ∀ {A B} (i : boundaryOps.Iso A B) (x : 𝒵obj ι[A]),
    val B (𝒵map (embedding.map (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue
      traceFolds i)) x) = 𝒵₁.map i (val A x)
  parity : ∀ A (x : 𝒵obj ι[A]),
    val A ((extendedGrade symmetricLaws boundaryGeometry sectors _).parity x) = (𝒵₁.grade A).parity (val A x)
  preservesUnit : val spatial.empty ((extendedUnitaryAtEmpty sectors cylinders spatial).symm 1) =
    𝒵₁.evolution.one
  tensor : ∀ A B (x : 𝒵obj ι[A]) (y : 𝒵obj ι[B]),
    val (disjointUnion.obj A B) (𝒵map (embeddingTensor symmetricLaws d[A] d[B]).hom
      ((extendedPair symmetricLaws sectors tensorators ι[A] ι[B]).pure x y)) =
      𝒵₁.tensor A B (HilbertTensor.pure (val A x) (val B y))

def restriction (hT : tensorators ∈ symmetricLaws.coherentTensorators sectors boundaryGeometry.unitorLaws
    boundaryGeometry.twistLaws) :
    FiberRestriction.{w} symmetricLaws boundaryGeometry sectors tensorators
      (symmetricLaws.fiberTheory sectors boundaryGeometry.unitorLaws boundaryGeometry.twistLaws tensorators
        hT).toQFTWithBilinearTensorMap.toFunctorialQFT where
  val := extendedBoundary sectors cylinders
  bordism := extendedBoundary_op sectors
  relabel := extendedBoundary_post symmetricLaws sectors
  parity := extendedBoundary_grade symmetricLaws boundaryGeometry sectors
  preservesUnit := (extendedBoundary_one sectors cylinders spatial).trans (sectors.fiberEvolution_one cylinders
    spatial).symm
  tensor A B x y := (extendedPair_restrict symmetricLaws sectors tensorators A B x y).trans
    ((symmetricLaws.fiberTheory sectors boundaryGeometry.unitorLaws boundaryGeometry.twistLaws tensorators
      hT).toQFTWithBilinearTensorMap.toFunctorialQFT_tensor_pure
      A B (extendedBoundary sectors cylinders A x) (extendedBoundary sectors cylinders B y)).symm

/-- The comparison can be transported along every unitary isomorphism
of QFTs, without changing the completed fiber functor. -/
def FiberRestriction.trans {symmetricLaws : boundaryOps.SymmetricLaws} {boundaryGeometry :
    boundaryOps.BoundaryGeometry}
    {sectors : SectorRepresentatives bordisms partitionFunction traceFolds} {tensorators :
      symmetricLaws.TensoratorMatrices sectors}
    {𝒵₁ : FunctorialQFT.{h} boundaryOps partitionFunction} {𝒵₂ : FunctorialQFT.{h'} boundaryOps
      partitionFunction}
    (e : FiberRestriction.{w} symmetricLaws boundaryGeometry sectors tensorators 𝒵₁) (i : 𝒵₁.Iso 𝒵₂) :
      FiberRestriction.{w} symmetricLaws boundaryGeometry sectors tensorators 𝒵₂ where
  val A := (e.val A).trans (i.val A)
  bordism f x := (congrArg (i.val _) (e.bordism f x)).trans (i.property.natural _ _ f _)
  relabel f x := (congrArg (i.val _) (e.relabel f x)).trans (i.property.boundary _ _ f _)
  parity A x := (congrArg (i.val _) (e.parity A x)).trans (i.property.even A _)
  preservesUnit := (congrArg (i.val _) e.preservesUnit).trans i.property.preservesUnit
  tensor A B x y := (congrArg (i.val _) (e.tensor A B x y)).trans (𝒵₁.iso_tensor 𝒵₂ i A B _ _)

end Wormholes.TracePairingData.CBU
