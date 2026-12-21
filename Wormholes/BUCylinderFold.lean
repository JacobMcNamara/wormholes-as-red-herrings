module

public import Wormholes.BUCompressedCylinder
public import Wormholes.BUImageBalance
public import Wormholes.BUProjectedCoevTranspose

/-!
# The ket of a cylinder restricted to the image X of a projector

Compose C_B(t) with the projector at each end. Its ket has target
X ⊔ X̄ after the identification of the dual projector with X̄.
Applying the twisted symmetry gives the ket with target X̄ ⊔ X.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

open BoundaryOps.SymmetricLaws

theorem cylinderEnd_outKet (cylinders : bordisms.CylinderSemigroup) (a : A.HSProjector) (s : ℝ) :
    a.outKet (cylinderEnd cylinders A s) = cylinderKet cylinders A s :=
  regularL_injective partitionFunction traceFolds cylinders ((a.outKet_regular _).trans (cylinderKet_regular
    cylinders A s).symm)

/-- The cylinder ket before the embedding as a one-term sum. -/
def cylinderKetMorphism (a : A.HSProjector) (s : ℝ) :
    identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.prod A (symmetricLaws.dualObj
      a) :=
  symmetricLaws.ketMorphism a a (cylinderEnd cylinders A s)

theorem cylinderKetMorphism_ket (a : A.HSProjector) (s : ℝ) :
    (emptyRep partitionFunction traceFolds spatial).outKet (cylinderKetMorphism symmetricLaws a s) =
      kets.ketHomUnitary partitionFunction A.obj A.obj (cylinderKet cylinders A s) := by
  rw [cylinderKetMorphism, symmetricLaws.ketMorphism_ket, cylinderEnd_outKet cylinders]

/-- Undoing the comparisons of the empty and product boundaries recovers
the original preparation. -/
theorem projectedState_recover (f : identityProjector partitionFunction traceFolds spatial.empty ⟶
    symmetricLaws.prod A B) :
    imageCompress ((imageUnit.{w} spatial partitionFunction traceFolds).inv ≫ projectedState symmetricLaws f ≫
      (imageTensor symmetricLaws A B).hom) = f := by
  rw [projectedState_map, Iso.inv_hom_id_assoc, imageCompress_map]

theorem projectedCylinder_ket (a : A.HSProjector) (s : ℝ) :
    (emptyRep partitionFunction traceFolds spatial).outKet (imageCompress ((imageUnit.{w} spatial
      partitionFunction traceFolds).inv ≫
      projectedState symmetricLaws (cylinderKetMorphism symmetricLaws a s) ≫ (imageTensor symmetricLaws A
        (symmetricLaws.dualObj a)).hom)) =
      kets.ketHomUnitary partitionFunction A.obj A.obj (cylinderKet cylinders A s) := by
  rw [projectedState_recover, cylinderKetMorphism_ket]

theorem projectedCoevCylinder_eq (a : A.HSProjector) (s : ℝ) :
    projectedState.{w} symmetricLaws (cylinderKetMorphism symmetricLaws a s) =
      projectedCoev symmetricLaws a ≫ (imageMap (cylinderEnd cylinders A s) ⊠ₘ 𝟙 _) := by
  rw [cylinderKetMorphism, ← symmetricLaws.coev_post, projectedState_tensorMap, imageMap_id]
  rfl

theorem projectedEvAdjointCylinder_eq (a : A.HSProjector) (s : ℝ) :
    projectedState.{w} symmetricLaws (cylinderKetMorphism symmetricLaws a s ≫ symmetricLaws.twistedSwap a
      (symmetricLaws.dualHSProjector a) twistLaws) =
      projectedEvAdjoint symmetricLaws twistLaws a ≫ (𝟙 _ ⊠ₘ imageMap (cylinderEnd cylinders A s)) := by
  rw [cylinderKetMorphism, ← symmetricLaws.coev_post, Category.assoc,
    symmetricLaws.twistedSwap_natural twistLaws a (symmetricLaws.dualHSProjector a) a
      (symmetricLaws.dualHSProjector a),
    ← Category.assoc, projectedState_tensorMap, imageMap_id]
  rfl

end Wormholes.TracePairingData.CBU
