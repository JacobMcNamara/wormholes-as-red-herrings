module

public import Wormholes.BUSectorTranspose
public import Wormholes.BUIncomingAction
public import Wormholes.BUOverlapTransposeNaturality

/-!
# Transposition and the action on ⟨⟨A|μ⟩⟩

Under ⟨⟨A|μ⟩⟩ ≃ ℋ_{Ā}^{μ̄}, precomposition by a bordism f corresponds
to postcomposition by (f̄)†.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

open BoundaryOps BoundaryOps.SymmetricLaws

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (i : sectors.Index) {A B : Obj}

theorem dualSectorEquiv_post (t : bordisms.HSHom partitionFunction A B)
    (y : HomFromSector.{w} sectors cylinders (symmetricLaws.dualSectorIndex sectors i) A) :
    (dualSectorEquiv symmetricLaws sectors i B (sectorMap sectors cylinders (symmetricLaws.dualSectorIndex
      sectors i)
      (imageEmbedding.{w}.map (regularArrow partitionFunction traceFolds t)) y)).val =
    compose partitionFunction traceFolds _ _ _ t (dualSectorEquiv symmetricLaws sectors i A y).val := by
  erw [dualSectorEquiv_val.{w} symmetricLaws sectors i (B := B), compressFromSector_sectorMap sectors cylinders
    (regularArrow partitionFunction traceFolds t) y,
    dualSectorEquiv_val symmetricLaws sectors i y, ← Category.assoc, hsProjector_post_regular, map_smul]
  rfl

theorem sectorTranspose_natural (f : bordisms.Hom B A) (y : HomToSector.{w} sectors cylinders i A) :
    sectorTranspose symmetricLaws unitorLaws sectors i B (incomingMap (sector_simple sectors cylinders i)
      (imageEmbedding.{w}.map (regularArrow partitionFunction traceFolds (bordisms.ket partitionFunction
        f))) y) =
    sectorMap sectors cylinders (symmetricLaws.dualSectorIndex sectors i)
      (imageEmbedding.{w}.map (regularArrow partitionFunction traceFolds (bordisms.ket partitionFunction
        (bordisms.dag (symmetricLaws.glue.conj f)))))
        (sectorTranspose symmetricLaws unitorLaws sectors i A y) := by
  apply (dualSectorEquiv symmetricLaws sectors i (kets.bar B)).injective
  apply Subtype.ext
  erw [sectorTranspose_apply symmetricLaws unitorLaws sectors i B, toHSToSector_pre sectors cylinders
    (bordisms.ket partitionFunction f) y,
    transposeOverlap_pre symmetricLaws unitorLaws partitionFunction traceFolds,
      dualSectorEquiv_post symmetricLaws sectors i, sectorTranspose_apply]

end Wormholes.TracePairingData.CBU
