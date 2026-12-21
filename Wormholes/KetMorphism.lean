module

public import Wormholes.ProjectorImageDual
public import Wormholes.HSProjectorSupport
public import Wormholes.HSProjectorOperations
public import Wormholes.PreparationNorm

/-!
# The ket identification on images of projectors

Let X and Y be images of Hilbert–Schmidt projectors.
Under (3.31), the conditions that the two projectors act as
identities on a morphism X → Y become the condition that its
ket belongs to the image of the projector for Y ⊔ X̄.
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

abbrev emptyRep (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    (spatial : bordisms.SpatialData) :=
  ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial

abbrev prepared (x : X.HSProjector) (Y : ProjectorImage bordisms partitionFunction traceFolds) :=
  identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.prod Y (symmetricLaws.dualObj x)

theorem ket_supported (f : X ⟶ Y) :
    compose partitionFunction traceFolds _ _ _ (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector
      x)).ket
      (kets.ketHomUnitary partitionFunction _ _ (x.outKet f)) = kets.ketHomUnitary partitionFunction _ _
        (x.outKet f) := by
  rw [symmetricLaws.ket_compression, x.compression_outKet y cylinders]

/-- The ket of f ∶ X → Y as a morphism ∅ → Y ⊔ X̄. -/
def ketMorphism (f : X ⟶ Y) : symmetricLaws.prepared x Y :=
  (emptyRep partitionFunction traceFolds spatial).ketHom (symmetricLaws.prodHSProjector y
    (symmetricLaws.dualHSProjector x))
    (kets.ketHomUnitary partitionFunction _ _ (x.outKet f)) (spatial.unit_right partitionFunction traceFolds _)
      (symmetricLaws.ket_supported x y f)

theorem ketMorphism_ket (f : X ⟶ Y) :
    (emptyRep partitionFunction traceFolds spatial).outKet (symmetricLaws.ketMorphism x y f) =
      kets.ketHomUnitary partitionFunction _ _ (x.outKet f) :=
  (emptyRep partitionFunction traceFolds spatial).outKet_ketHom _ cylinders _ _ _

theorem morphismOfKet_supported (f : symmetricLaws.prepared x Y) :
    let a := (kets.ketHomUnitary partitionFunction X.obj Y.obj).symm ((emptyRep partitionFunction traceFolds
      spatial).outKet f)
    compose partitionFunction traceFolds _ _ _ a x.ket = a ∧ compose partitionFunction traceFolds _ _ _ y.ket
      a = a := by
  dsimp only
  apply (x.supported_iff y cylinders _).mpr
  apply (kets.ketHomUnitary partitionFunction _ _).injective
  rw [← symmetricLaws.ket_compression, (kets.ketHomUnitary partitionFunction X.obj Y.obj).apply_symm_apply
    ((emptyRep partitionFunction traceFolds spatial).outKet f)]
  exact (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector x)).support_in cylinders f _
    ((emptyRep partitionFunction traceFolds spatial).outKet_regular f)

/-- Recover the morphism X → Y from its ket. -/
def morphismOfKet (f : symmetricLaws.prepared x Y) : X ⟶ Y :=
  x.ketHom y _ (symmetricLaws.morphismOfKet_supported x y f).1 (symmetricLaws.morphismOfKet_supported x y f).2

theorem morphismOfKet_ket (f : symmetricLaws.prepared x Y) :
    x.outKet (symmetricLaws.morphismOfKet x y f) =
      (kets.ketHomUnitary partitionFunction X.obj Y.obj).symm ((emptyRep partitionFunction traceFolds
        spatial).outKet f) :=
  x.outKet_ketHom _ cylinders _ _ _

def ketMorphismEquiv : (X ⟶ Y) ≃ₗ[ℂ] symmetricLaws.prepared x Y where
  toFun := symmetricLaws.ketMorphism x y
  invFun := symmetricLaws.morphismOfKet x y
  left_inv f := by
    apply x.outKet_injective
    rw [symmetricLaws.morphismOfKet_ket, symmetricLaws.ketMorphism_ket, LinearIsometryEquiv.symm_apply_apply]
  right_inv f := by
    apply (emptyRep partitionFunction traceFolds spatial).outKet_injective
    rw [symmetricLaws.ketMorphism_ket, symmetricLaws.morphismOfKet_ket]
    exact (kets.ketHomUnitary partitionFunction X.obj Y.obj).apply_symm_apply _
  map_add' f g := by
    apply (emptyRep partitionFunction traceFolds spatial).outKet_injective
    rw [ProjectorImage.HSProjector.outKet_add, symmetricLaws.ketMorphism_ket, symmetricLaws.ketMorphism_ket,
      symmetricLaws.ketMorphism_ket,
      ProjectorImage.HSProjector.outKet_add, map_add]
    rfl
  map_smul' c f := by
    apply (emptyRep partitionFunction traceFolds spatial).outKet_injective
    rw [ProjectorImage.HSProjector.outKet_smul, symmetricLaws.ketMorphism_ket, symmetricLaws.ketMorphism_ket,
      ProjectorImage.HSProjector.outKet_smul, map_smul]
    rfl

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
