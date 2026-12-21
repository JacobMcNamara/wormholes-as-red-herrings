module

public import Wormholes.DualLabel

/-!
# Changing the labels of the two endpoints

A unitary identification of a simple dual with a chosen representative
gives a change of coordinates on any supported hom space.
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


namespace ProjectorImage
variable {X X' Y Y' : ProjectorImage bordisms partitionFunction traceFolds}

def homRebase (e : X' ≅ X) (d : Y ≅ Y') : (X ⟶ Y) ≃ₗ[ℂ] (X' ⟶ Y') where
  toFun f := e.hom ≫ f ≫ d.hom
  invFun g := e.inv ≫ g ≫ d.inv
  left_inv f := by simp
  right_inv g := by simp
  map_add' f g := by simp [Preadditive.comp_add, Preadditive.add_comp]
  map_smul' c f := by simp [Linear.smul_comp, Linear.comp_smul]

end ProjectorImage

namespace BoundaryOps.SymmetricLaws

variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
  SectorRepresentatives bordisms partitionFunction traceFolds)
  (i j : sectors.Index)

def pairDualIso :
    symmetricLaws.pairObj sectors i (symmetricLaws.dualSectorIndex sectors j) ≅ symmetricLaws.prod
      (sectors.rep i) (symmetricLaws.dualObj (repHSProjector cylinders sectors j)) :=
  symmetricLaws.ketBoundaryIsos.partialComposition.tensorIso partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing (Iso.refl _) (symmetricLaws.dualSectorIso sectors j)

def sectorCoev : identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.pairObj sectors i
    (symmetricLaws.dualSectorIndex sectors i) :=
  symmetricLaws.coev (repHSProjector cylinders sectors i) ≫ (symmetricLaws.pairDualIso sectors i i).inv

theorem sectorCoev_nonzero : symmetricLaws.sectorCoev sectors i ≠ 0 := by
  intro hz
  have h := congrArg (fun a => a ≫ (symmetricLaws.pairDualIso sectors i i).hom) hz
  apply symmetricLaws.coev_ne_zero (repHSProjector cylinders sectors i) (sectors.minimal i)
  simpa [sectorCoev] using h

theorem pairDualIso_unitary : (symmetricLaws.pairDualIso sectors i j).inv =
    imageDagger partitionFunction traceFolds (symmetricLaws.pairDualIso sectors i j).hom :=
  symmetricLaws.ketBoundaryIsos.partialComposition.tensorIso_unitary partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing _ _
    (imageDagger_id partitionFunction traceFolds _).symm (symmetricLaws.dualSectorIso_unitary sectors j)

theorem sectorCoev_pairing :
    symmetricLaws.sectorCoev sectors i ≫ imageDagger partitionFunction traceFolds (symmetricLaws.sectorCoev
      sectors i) =
      (sectors.d cylinders i : ℂ) • 𝟙 (identityProjector partitionFunction traceFolds spatial.empty) := by
  have hd : imageDagger partitionFunction traceFolds (symmetricLaws.pairDualIso sectors i i).inv =
    (symmetricLaws.pairDualIso sectors i i).hom := by
    rw [symmetricLaws.pairDualIso_unitary, imageDagger_invol]
  rw [sectorCoev, imageDagger_comp, hd, Category.assoc, Iso.inv_hom_id_assoc, symmetricLaws.coev_size]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
