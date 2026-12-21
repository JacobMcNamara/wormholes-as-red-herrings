module

public import Wormholes.BUFiniteBarTest
public import Wormholes.BUFiniteCoevNaturality

/-!
# The two isomorphisms Ȳ ⊗ X̄ ≅ overline{X ⊗ Y}

One comes from rigidity, the other from conjugation of spatial manifolds.
They agree on all finite-dimensional objects if and only if for images
of minimal projectors the nested coevaluations, followed by the geometric
isomorphism, give the coevaluation of X ⊗ Y. This can be checked using
the limits of the projected cylinder states.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 30000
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


local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws

attribute [local irreducible] SectorResolution.rightPairing SectorResolution.leftPairing
  SectorResolution.resolvedCoev SectorResolution.resolvedEvAdjoint

variable (ν : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar B) (kets.bar A))
  (kets.bar (disjointUnion.obj A B)))
  (hν : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (ν B V) (boundaryOps.pre (ν A C) (disjointUnion.pair (symmetricLaws.glue.conj g)
      (symmetricLaws.glue.conj f))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

local notation "Φ" => barTensorRevIso symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry ν hν


/-- The identity for coevaluations using the geometric isomorphism Ȳ ⊗ X̄ ≅ overline{X ⊗ Y}. -/
def TensorCoevIdentity (a : A.HSProjector) (b : B.HSProjector) : Prop :=
  tensorCoev.{w} symmetricLaws boundaryGeometry (barCoev symmetricLaws boundaryGeometry.unitorLaws a)
    (barCoev symmetricLaws boundaryGeometry.unitorLaws b) ≫
    (𝟙 (ofProjector.{w} A ⊠ ofProjector.{w} B) ⊠ₘ
      (Φ (ofProjector A) (ofProjector B)).hom) =
    barCoev symmetricLaws boundaryGeometry.unitorLaws (symmetricLaws.prodHSProjector a b) ≫
      ((imageTensor symmetricLaws A B).inv ⊠ₘ conjugateMap (imageTensor symmetricLaws A B).inv)

theorem finiteBarTensor_image_iff (a : A.HSProjector) (b : B.HSProjector)
    (ha : IsFiniteDimensional cylinders (ofProjector.{w} A))
    (hb : IsFiniteDimensional cylinders (ofProjector.{w} B)) :
    (finiteBarTensor symmetricLaws boundaryGeometry ha hb).hom = (Φ (ofProjector A) (ofProjector B)).hom ↔
      TensorCoevIdentity.{w} symmetricLaws boundaryGeometry ν hν a b := by
  rw [finiteBarTensor_eq_iff, finiteCoev_geometric symmetricLaws boundaryGeometry.unitorLaws a,
    finiteCoev_geometric symmetricLaws boundaryGeometry.unitorLaws b, finiteCoev_imageTensor symmetricLaws
      boundaryGeometry a b]
  exact Iff.rfl

theorem finiteBarTensor_geometric_iff (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds) :
    (∀ {X Y : CBU.{w} bordisms partitionFunction traceFolds} (hx : IsFiniteDimensional cylinders X)
      (hy : IsFiniteDimensional cylinders Y),
      (finiteBarTensor symmetricLaws boundaryGeometry hx hy).hom = (Φ X Y).hom) ↔
    (∀ (A B : ProjectorImage bordisms partitionFunction traceFolds) (ha : A.IsMinimal) (hb : B.IsMinimal),
      TensorCoevIdentity.{w} symmetricLaws boundaryGeometry ν hν (A.hsProjector cylinders ha)
        (B.hsProjector cylinders hb)) := by
  constructor
  · intro h A B ha hb
    exact (finiteBarTensor_image_iff symmetricLaws boundaryGeometry ν hν (A.hsProjector cylinders ha)
      (B.hsProjector cylinders hb)
      ((sector_of_minimal.{w} cylinders A ha).finiteDimensional cylinders)
      ((sector_of_minimal.{w} cylinders B hb).finiteDimensional cylinders)).mp (h _ _)
  · intro h X Y hx hy
    refine finiteBarTensor_of_sectors symmetricLaws boundaryGeometry ν hν hx hy ?_
    intro A B ha hb
    exact (finiteBarTensor_image_iff symmetricLaws boundaryGeometry ν hν (A.hsProjector cylinders ha)
      (B.hsProjector cylinders hb)
      _ _).mpr (h A B ha hb)

end Wormholes.TracePairingData.CBU
