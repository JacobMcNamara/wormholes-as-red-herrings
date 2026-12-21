module

public import Wormholes.BUBarFromTests
public import Wormholes.BUFiniteTensorDensity
public import Wormholes.BUCompletedDoubleComparison
public import Wormholes.BUConjugationTensorFromKets

/-!
# Detection of coherence on the finite part of the baby universe category

The three tests use weak-star resolutions, including on tensor products.
Conjugation is full and carries finite-dimensional objects to finite-dimensional
objects. Thus finite products suffice to test the coherent comparisons.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 21000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap


local notation "𝕋" => tensorPresentation symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
local notation "𝔅" => barFunctor symmetricLaws boundaryGeometry.unitorLaws
local notation "𝔍" => IsFiniteDimensional cylinders

theorem finiteTensorTests (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) :
    (𝕋).TensorTests (𝔍 : CBU.{w} bordisms partitionFunction traceFolds → Prop) where
  single _ _ h := finite_source_ext cylinders h
  pair f g h := tensor_ext_finite_sources symmetricLaws f g h
  triple f g h := triple_ext_finite_sources symmetricLaws f g h

theorem barFunctor_full (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) :
    (barFunctor.{w} symmetricLaws boundaryGeometry.unitorLaws (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)).Full :=
  (geometricBarEquivalence.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)).full_functor

theorem finite_bar_closed (hx : 𝔍 X) : 𝔍 ((𝔅).obj X) := hx.bar symmetricLaws boundaryGeometry

end Wormholes.TracePairingData.CBU
