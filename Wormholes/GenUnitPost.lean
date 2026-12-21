module

public import Wormholes.FiberPost
public import Wormholes.RepresentativeUnitors

/-!
# Unit insertions on arbitrary sector generators

Only the source of a column needs a representing ket. The target can be
any projection, including the identity of an infinite boundary space.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  {i : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

/-- An equality on the generating kets suffices for transport by a
boundary identification. -/
theorem post_basisTensor_of_outKet (v : boundaryOps.Iso X.obj Y.obj) (a : FiberIndex cylinders sectors i)
    (f : sectors.rep i ⟶ X) (g : sectors.rep i ⟶ Y)
    (h : symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (sectors.rep i).obj v ((repHSProjector
      cylinders sectors i).outKet f) =
      (repHSProjector cylinders sectors i).outKet g) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue v (sectors.basisTensor
      cylinders a f) = sectors.basisTensor cylinders a g := by
  have he : sectors.hsSectorMap cylinders i _ (symmetricLaws.ketBoundaryIsos.postFamily_mem partitionFunction
    symmetricLaws.glue traceFolds v) (sectors.sectorKet cylinders f) =
      sectors.sectorKet cylinders g := Subtype.ext h
  rw [sectors.fiberPost_apply, SectorRepresentatives.basisTensor, SectorRepresentatives.basisTensor,
    sectors.fiberMap_single, map_smul, he]

variable (unitorLaws : boundaryOps.UnitorLaws)

theorem post_unitL_basisTensor (a : FiberIndex cylinders sectors i) (f : sectors.rep i ⟶ X) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.unitL X.obj)
      (sectors.basisTensor cylinders a f) =
      sectors.basisTensor cylinders a ((symmetricLaws.unitLSector sectors unitorLaws i).hom ≫
        symmetricLaws.tensorMap (sectors.unitIso spatial).hom f) := by
  let x := repHSProjector cylinders sectors i
  let e := ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial
  have he : (symmetricLaws.unitLSector sectors unitorLaws i).hom ≫ symmetricLaws.tensorMap (sectors.unitIso
    spatial).hom f =
      (symmetricLaws.unitLIso x unitorLaws).hom ≫ symmetricLaws.tensorMap (𝟙 (identityProjector
        partitionFunction traceFolds spatial.empty)) f := by
    change ((symmetricLaws.unitLIso x unitorLaws).hom ≫ symmetricLaws.tensorMap (sectors.unitIso spatial).inv
      (𝟙 (sectors.rep i))) ≫ _ = _
    rw [Category.assoc, ← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp, Iso.inv_hom_id,
      Category.id_comp]
  rw [he]
  refine symmetricLaws.post_basisTensor_of_outKet sectors (i := i) (X := X) (Y := symmetricLaws.prod
    (identityProjector partitionFunction traceFolds spatial.empty) X)
    (boundaryOps.unitL X.obj) a f ((symmetricLaws.unitLIso x unitorLaws).hom ≫ symmetricLaws.tensorMap (𝟙
      (identityProjector partitionFunction traceFolds spatial.empty)) f) ?_
  rw [x.outKet_comp cylinders (symmetricLaws.prodHSProjector e x), symmetricLaws.outKet_post x
    (boundaryOps.unitL _) (symmetricLaws.unitLIso x unitorLaws).hom rfl,
    symmetricLaws.outKet_tensor e x, e.outKet_id cylinders]
  have h := symmetricLaws.ketBoundaryIsos.unitL_compose partitionFunction traceFolds unitorLaws
    (x.outKet f) x.ket
  rw [x.outKet_compose_ket cylinders f] at h
  exact h

theorem post_unitR_basisTensor (a : FiberIndex cylinders sectors i) (f : sectors.rep i ⟶ X) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.unitR X.obj)
      (sectors.basisTensor cylinders a f) =
      sectors.basisTensor cylinders a ((symmetricLaws.unitRSector sectors unitorLaws i).hom ≫
        symmetricLaws.tensorMap f (sectors.unitIso spatial).hom) := by
  let x := repHSProjector cylinders sectors i
  let e := ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial
  have he : (symmetricLaws.unitRSector sectors unitorLaws i).hom ≫ symmetricLaws.tensorMap f
    (sectors.unitIso spatial).hom =
      (symmetricLaws.unitRIso x unitorLaws).hom ≫ symmetricLaws.tensorMap f (𝟙 (identityProjector
        partitionFunction traceFolds spatial.empty)) := by
    change ((symmetricLaws.unitRIso x unitorLaws).hom ≫ symmetricLaws.tensorMap (𝟙 (sectors.rep i))
      (sectors.unitIso spatial).inv) ≫ _ = _
    rw [Category.assoc, ← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp, Iso.inv_hom_id,
      Category.id_comp]
  rw [he]
  refine symmetricLaws.post_basisTensor_of_outKet sectors (i := i) (X := X) (Y := symmetricLaws.prod X
    (identityProjector partitionFunction traceFolds spatial.empty))
    (boundaryOps.unitR X.obj) a f ((symmetricLaws.unitRIso x unitorLaws).hom ≫ symmetricLaws.tensorMap f (𝟙
      (identityProjector partitionFunction traceFolds spatial.empty))) ?_
  rw [x.outKet_comp cylinders (symmetricLaws.prodHSProjector x e), symmetricLaws.outKet_post x
    (boundaryOps.unitR _) (symmetricLaws.unitRIso x unitorLaws).hom rfl,
    symmetricLaws.outKet_tensor x e, e.outKet_id cylinders]
  have h := symmetricLaws.ketBoundaryIsos.unitR_compose partitionFunction traceFolds unitorLaws
    (x.outKet f) x.ket
  rw [x.outKet_compose_ket cylinders f] at h
  exact h

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
