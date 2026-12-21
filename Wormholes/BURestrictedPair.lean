module

public import Wormholes.BUExtendedComparison

/-!
# The completed tensor comparison with target a disjoint union

Compose the tensor product of the completed spaces with the isomorphism
from the pair of embedded objects to the embedded geometric union.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 130000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (tensorators : symmetricLaws.TensoratorMatrices sectors)
variable {A B : Obj}

local notation "d[" A "]" => (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "ι[" A "]" => embedding.obj d[A]
local notation "𝒵obj" => extendedSpace sectors cylinders
local notation "boundaryEquiv" => extendedBoundary sectors cylinders

attribute [local irreducible] CBU.instCategory embedding extendedMap extendedPair extendedBoundary

def restrictedPair (A B : Obj) :
    HilbertPair (𝒵obj (embedding.{w}.obj d[A])) (𝒵obj (embedding.{w}.obj d[B]))
      (𝒵obj (embedding.{w}.obj d[disjointUnion.obj A B])) :=
  (extendedPair symmetricLaws sectors tensorators ι[A] ι[B]).transport (LinearIsometryEquiv.refl ℂ _)
    (LinearIsometryEquiv.refl ℂ _)
    (extendedUnitary sectors cylinders (embeddingTensor symmetricLaws d[A] d[B])
      (embeddingTensor_unitary symmetricLaws d[A] d[B]))

theorem restrictedPair_apply (A B : Obj) (x : 𝒵obj (embedding.{w}.obj d[A]))
    (y : 𝒵obj (embedding.{w}.obj d[B])) :
    (restrictedPair symmetricLaws sectors tensorators A B).pure x y =
      extendedMap sectors cylinders (embeddingTensor symmetricLaws d[A] d[B]).hom
        ((extendedPair symmetricLaws sectors tensorators ι[A] ι[B]).pure x y) := rfl

theorem restrictedPair_compare (A B : Obj) (x : 𝒵obj (embedding.{w}.obj d[A]))
    (y : 𝒵obj (embedding.{w}.obj d[B])) :
    boundaryEquiv (disjointUnion.obj A B) ((restrictedPair symmetricLaws sectors tensorators A B).pure x y) =
      (symmetricLaws.fiberHilbertPair sectors tensorators A B).pure (boundaryEquiv A x) (boundaryEquiv B y) :=
  (congrArg (boundaryEquiv (disjointUnion.obj A B)) (restrictedPair_apply symmetricLaws sectors tensorators
    A B x y)).trans
    (extendedPair_restrict symmetricLaws sectors tensorators A B x y)

end Wormholes.TracePairingData.CBU
