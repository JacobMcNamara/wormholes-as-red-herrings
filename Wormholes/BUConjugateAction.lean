module

public import Wormholes.BUSectorDaggerConjugate

/-!
# Conjugation and precomposition in a sector

The operation f ↦ f̄† reverses composition in 𝒞_BU^HS. Thus
precomposition by f corresponds to postcomposition by f̄† in
the conjugate sector. On bordism kets this uses the conjugation
and dagger of bordisms.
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

theorem sectorDaggerConjugate_natural (t : bordisms.HSHom partitionFunction B A)
    (y : HomToSector.{w} sectors cylinders i A) :
    sectorDaggerConjugate symmetricLaws unitorLaws sectors i B (incomingMap (sector_simple sectors cylinders i)
      (imageEmbedding.{w}.map (regularArrow partitionFunction traceFolds t)) y) =
    sectorMap sectors cylinders (symmetricLaws.dualSectorIndex sectors i)
      (imageEmbedding.{w}.map (regularArrow partitionFunction traceFolds (daggerConjugate symmetricLaws
        unitorLaws partitionFunction traceFolds B A t)))
        (sectorDaggerConjugate symmetricLaws unitorLaws sectors i A y) := by
  apply (dualSectorEquiv symmetricLaws sectors i (kets.bar B)).injective
  apply Subtype.ext
  erw [sectorDaggerConjugate_apply symmetricLaws unitorLaws sectors i B, toHSToSector_pre sectors cylinders t y,
    daggerConjugate_comp, dualSectorEquiv_post symmetricLaws sectors i, sectorDaggerConjugate_apply]

theorem sectorDaggerConjugate_natural_ket (f : bordisms.Hom B A) (y : HomToSector.{w} sectors cylinders i A) :
    sectorDaggerConjugate symmetricLaws unitorLaws sectors i B (incomingMap (sector_simple sectors cylinders i)
      (imageEmbedding.{w}.map (regularArrow partitionFunction traceFolds (bordisms.ket partitionFunction
        f))) y) =
    sectorMap sectors cylinders (symmetricLaws.dualSectorIndex sectors i)
      (imageEmbedding.{w}.map (regularArrow partitionFunction traceFolds (bordisms.ket partitionFunction
        (bordisms.dag (symmetricLaws.glue.conj f)))))
        (sectorDaggerConjugate symmetricLaws unitorLaws sectors i A y) := by
  rw [← daggerConjugate_ket symmetricLaws unitorLaws partitionFunction traceFolds f]
  exact sectorDaggerConjugate_natural symmetricLaws unitorLaws sectors i _ y

end Wormholes.TracePairingData.CBU
