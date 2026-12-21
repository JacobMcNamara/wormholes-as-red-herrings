module

public import Wormholes.HilbertPair
public import Wormholes.FiberNatural
public import Wormholes.BoundaryMultiplier

/-!
# The tensor product map for the extended Hilbert spaces (9.10)

The map associated to a solution of the tensorator equations realizes
the Hilbert tensor product. It is natural for all morphisms of the
double commutant.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

set_option synthInstance.maxHeartbeats 80000

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (tensorators :
    symmetricLaws.TensoratorMatrices sectors)

/-- The Hilbert tensor product of ℋ̃_A and ℋ̃_B, realized on ℋ̃_{A ⊔ B}. -/
def fiberHilbertPair (A B : Obj) :
    HilbertPair (sectors.extendedHilbert cylinders A) (sectors.extendedHilbert cylinders B)
      (sectors.extendedHilbert cylinders (disjointUnion.obj A B)) where
  pure := symmetricLaws.fiberPure sectors tensorators A B
  pure_inner := symmetricLaws.fiberPure_inner sectors tensorators A B
  pure_dense := symmetricLaws.fiberPure_dense sectors tensorators A B

theorem fiberHilbertPair_pure (A B : Obj) (x : sectors.extendedHilbert cylinders A)
    (y : sectors.extendedHilbert cylinders B) :
    (symmetricLaws.fiberHilbertPair sectors tensorators A B).pure x y = symmetricLaws.fiberPure sectors
      tensorators A B x y := rfl

theorem fiberHilbertPair_natural {A B C E : Obj}
    (f : (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds) ⟶ ⟨B⟩) (g :
      (⟨C⟩ : CBUvN bordisms partitionFunction traceFolds) ⟶ ⟨E⟩)
    (x : sectors.extendedHilbert cylinders A) (y : sectors.extendedHilbert cylinders C) :
    sectors.fiberMap cylinders (A := disjointUnion.obj A C) (B := disjointUnion.obj B E)
      (symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing f g).val
      (symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing f g).property
      ((symmetricLaws.fiberHilbertPair sectors tensorators A C).pure x y) =
    (symmetricLaws.fiberHilbertPair sectors tensorators B E).pure (sectors.fiberMap cylinders (A := A)
      (B := B) f.val f.property x)
      (sectors.fiberMap cylinders (A := C) (B := E) g.val g.property y) :=
  symmetricLaws.fiberPure_map sectors tensorators (A := A) (B := B) (C := C) (E := E)
    f.val g.val f.property g.property x y

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
