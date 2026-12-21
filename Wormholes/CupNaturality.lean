module

public import Wormholes.SectorCoevaluation
public import Wormholes.DualEndHom

/-!
# The transpose identity for coev_X

Applying f to X in coev_X gives the ket of f. An endomorphism of X
can equivalently act by its transpose on X̄. Contracting with the
adjoint of coev_X gives the trace.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)

theorem ketMorphism_natural (f : X ⟶ Y) (g : Y ⟶ V) (d : X ⟶ X) :
    symmetricLaws.ketMorphism x y f ≫ symmetricLaws.tensorMap g (symmetricLaws.dualEndHom x d) =
      symmetricLaws.ketMorphism x v ((d ≫ f) ≫ g) := by
  apply (emptyRep partitionFunction traceFolds spatial).outKet_injective
  rw [(emptyRep partitionFunction traceFolds spatial).outKet_comp cylinders (symmetricLaws.prodHSProjector y
    (symmetricLaws.dualHSProjector x))]
  unfold tensorMap
  rw [symmetricLaws.outKet_tensor, symmetricLaws.dualEndHom_ket, symmetricLaws.ketMorphism_ket,
    symmetricLaws.ketMorphism_ket,
    x.outKet_comp cylinders y, x.outKet_comp cylinders x]
  change compose partitionFunction traceFolds _ _ _
    (disjointUnion.tensor partitionFunction _ _ _ _ (y.outKet g) (symmetricLaws.ketBoundaryIsos.transposeEnd
      partitionFunction X.obj (x.outKet d)))
    (kets.ketHomUnitary partitionFunction _ _ (x.outKet f)) = _
  rw [symmetricLaws.ketBoundaryIsos.transposeEnd_eq partitionFunction traceFolds symmetricLaws.glue,
    symmetricLaws.ketBoundaryIsos.ketHom_partial_comp partitionFunction traceFolds symmetricLaws.glue,
    compose_assoc]

theorem ketMorphism_post (f : X ⟶ Y) (g : Y ⟶ V) :
    symmetricLaws.ketMorphism x y f ≫ symmetricLaws.tensorMap g (𝟙 (symmetricLaws.dualObj x)) =
      symmetricLaws.ketMorphism x v (f ≫ g) := by
  simpa only [symmetricLaws.dualEndHom_id, Category.id_comp] using symmetricLaws.ketMorphism_natural x y v f g
    (𝟙 X)

theorem coev_post (f : X ⟶ Y) :
    symmetricLaws.coev x ≫ symmetricLaws.tensorMap f (𝟙 (symmetricLaws.dualObj x)) =
      symmetricLaws.ketMorphism x y f := by
  rw [coev, symmetricLaws.ketMorphism_post x x y, Category.id_comp]

theorem coev_slide (d : X ⟶ X) :
    symmetricLaws.coev x ≫ symmetricLaws.tensorMap (𝟙 X) (symmetricLaws.dualEndHom x d) =
      symmetricLaws.coev x ≫ symmetricLaws.tensorMap d (𝟙 (symmetricLaws.dualObj x)) := by
  rw [symmetricLaws.coev_post x x, coev, symmetricLaws.ketMorphism_natural x x x, Category.comp_id,
    Category.comp_id]

theorem coev_trace {sectors : SectorRepresentatives bordisms partitionFunction traceFolds} (resolution :
    sectors.Resolution X) (d : X ⟶ X) :
    (symmetricLaws.coev x ≫ symmetricLaws.tensorMap d (𝟙 (symmetricLaws.dualObj x))) ≫
      imageDagger partitionFunction traceFolds (symmetricLaws.coev x) =
      (resolution.decomposition.operator cylinders resolution.decomposition d).trace • 𝟙 (identityProjector
        partitionFunction traceFolds spatial.empty) := by
  rw [symmetricLaws.coev_post x x, coev, symmetricLaws.ketMorphism_pairing, x.outKet_id cylinders,
    ← resolution.trace_operator cylinders (symmetricLaws.integralSectorDimensions sectors) d _ x.eq]
  rfl

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
