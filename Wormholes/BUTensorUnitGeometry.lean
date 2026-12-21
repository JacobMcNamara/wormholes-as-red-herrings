module

public import Wormholes.BoundaryMultiplier
public import Wormholes.SectorDimension
public import Wormholes.KetNaturality

/-!
# Naturality of the unit isomorphisms for bounded multipliers

Cut a short cylinder from each test bordism. Under
the unit isomorphism the ket of the cylinder is tensored with
|∅⟩. The product multiplier acts by the original operator on the
first tensor factor and by the identity on |∅⟩.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
  {A B : CBUvN bordisms partitionFunction traceFolds}

include unitorLaws

/-- Adjoining an empty left component commutes with every bounded arrow. -/
theorem vNTensorMap_unitL (f : A ⟶ B) :
    f ≫ symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
      (boundaryOps.unitL B.obj) =
      symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
        (boundaryOps.unitL A.obj) ≫
        symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
          symmetricLaws.coherent.gluing
          (𝟙 (⟨spatial.empty⟩ : CBUvN bordisms partitionFunction traceFolds)) f := by
  have h := symmetricLaws.ketBoundaryIsos.partialComposition.product_inBicommutant partitionFunction traceFolds
    cylinders symmetricLaws.coherent.gluing
    (inBicommutant_id partitionFunction traceFolds spatial.empty) f.property
  apply Subtype.ext
  funext X
  apply ContinuousLinearMap.ext_on (bordisms.homKernel partitionFunction X A.obj).dense_span_ket
  rintro _ ⟨x, rfl⟩
  change symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.unitL B.obj)
    (f.val X (bordisms.ket partitionFunction x)) =
    symmetricLaws.ketBoundaryIsos.partialComposition.product partitionFunction (fun Y =>
      ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction Y spatial.empty)) f.val X
      (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.unitL A.obj)
        (bordisms.ket partitionFunction x))
  obtain ⟨_, _, y, rfl⟩ := cylinders.cut x
  rw [← compose_ket partitionFunction traceFolds, multiplier_compose partitionFunction traceFolds f.property,
    symmetricLaws.ketBoundaryIsos.unitL_compose partitionFunction traceFolds unitorLaws,
      symmetricLaws.ketBoundaryIsos.unitL_compose partitionFunction traceFolds unitorLaws,
      multiplier_compose partitionFunction traceFolds h,
    symmetricLaws.ketBoundaryIsos.partialComposition.product_tensor partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing (inBicommutant_id partitionFunction traceFolds spatial.empty) f.property,
    ContinuousLinearMap.id_apply]

/-- Adjoining an empty right component commutes with every bounded arrow. -/
theorem vNTensorMap_unitR (f : A ⟶ B) :
    f ≫ symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
      (boundaryOps.unitR B.obj) =
      symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
        (boundaryOps.unitR A.obj) ≫
        symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
          symmetricLaws.coherent.gluing
          f (𝟙 (⟨spatial.empty⟩ : CBUvN bordisms partitionFunction traceFolds)) := by
  have h := symmetricLaws.ketBoundaryIsos.partialComposition.product_inBicommutant partitionFunction traceFolds
    cylinders symmetricLaws.coherent.gluing
    f.property (inBicommutant_id partitionFunction traceFolds spatial.empty)
  apply Subtype.ext
  funext X
  apply ContinuousLinearMap.ext_on (bordisms.homKernel partitionFunction X A.obj).dense_span_ket
  rintro _ ⟨x, rfl⟩
  change symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.unitR B.obj)
    (f.val X (bordisms.ket partitionFunction x)) =
    symmetricLaws.ketBoundaryIsos.partialComposition.product partitionFunction f.val (fun Y =>
      ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction Y spatial.empty)) X
      (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.unitR A.obj)
        (bordisms.ket partitionFunction x))
  obtain ⟨_, _, y, rfl⟩ := cylinders.cut x
  rw [← compose_ket partitionFunction traceFolds, multiplier_compose partitionFunction traceFolds f.property,
    symmetricLaws.ketBoundaryIsos.unitR_compose partitionFunction traceFolds unitorLaws,
      symmetricLaws.ketBoundaryIsos.unitR_compose partitionFunction traceFolds unitorLaws,
      multiplier_compose partitionFunction traceFolds h,
    symmetricLaws.ketBoundaryIsos.partialComposition.product_tensor partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing f.property (inBicommutant_id partitionFunction traceFolds spatial.empty),
    ContinuousLinearMap.id_apply]

end Wormholes.TracePairingData.CBU
