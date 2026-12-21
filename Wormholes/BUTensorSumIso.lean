module

public import Wormholes.BUReindexNatural
public import Wormholes.BUBarSwap
public import Wormholes.BUTensorAssocGeometry

/-!
# Exchange and reassociation on Hilbert sums

The index bijections and boundary maps act together. The naturality
squares on bounded arrows follow by testing every matrix entry.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BUSum

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)
  {X X' Y Y' V V' : BUSum.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor disjointUnion
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing

def tensorSwap (X Y : BUSum.{w} bordisms partitionFunction traceFolds) : X ⊠ Y ⟶ Y ⊠ X :=
  reindex (X := X ⊠ Y) (Y := Y ⊠ X) symmetricLaws (Equiv.prodComm _ _)
    (fun p => boundaryOps.swap (X.summand p.2) (Y.summand p.1))

def tensorAssoc (X Y V : BUSum.{w} bordisms partitionFunction traceFolds) : (X ⊠ Y) ⊠ V ⟶ X ⊠ Y ⊠ V :=
  reindex (X := (X ⊠ Y) ⊠ V) (Y := X ⊠ Y ⊠ V) symmetricLaws (Equiv.prodAssoc _ _ _).symm
    (fun p => boundaryOps.assoc (X.summand p.1) (Y.summand p.2.1) (V.summand p.2.2))

theorem tensorSwap_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊠ₘ g) ≫ tensorSwap symmetricLaws X' Y' = tensorSwap symmetricLaws X Y ≫ (g ⊠ₘ f) := by
  unfold tensorSwap
  apply reindex_natural
  rintro ⟨j,i⟩ ⟨l,k⟩
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, component_tensorMap]
  exact CBU.vNTensorMap_swap symmetricLaws partitionFunction traceFolds (component f i k) (component g j l)

theorem tensorAssoc_natural (f : X ⟶ X') (g : Y ⟶ Y') (h : V ⟶ V') :
    ((f ⊠ₘ g) ⊠ₘ h) ≫ tensorAssoc symmetricLaws X' Y' V' =
      tensorAssoc symmetricLaws X Y V ≫ (f ⊠ₘ g ⊠ₘ h) := by
  unfold tensorAssoc
  apply reindex_natural
  rintro ⟨i,j,b⟩ ⟨k,l,c⟩
  erw [component_tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.coherent.gluing (f ⊠ₘ g) h (i,j) b (k,l) c,
    component_tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders
      symmetricLaws.coherent.gluing f (g ⊠ₘ h) i (j,b) k (l,c),
    component_tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders
      symmetricLaws.coherent.gluing f g i j k l, component_tensorMap
      symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing g h j b l c]
  exact CBU.vNTensorMap_assoc symmetricLaws partitionFunction traceFolds (component f i k) (component g j l)
    (component h b c)

end Wormholes.TracePairingData.BUSum
