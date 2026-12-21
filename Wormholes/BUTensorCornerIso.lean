module

public import Wormholes.BUTensorGlue
public import Wormholes.BUTensorSumIso
public import Wormholes.BUAmbientMap

/-!
# Exchange and reassociation on projection images

The naturality squares for the projections supply exactly the support
equalities required to restrict the two unitary reindexings.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BUSum

set_option maxHeartbeats 270000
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
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

@[simp] theorem tensorSwap_dagger (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    tensorSwap symmetricLaws X Y ≫ dagger (tensorSwap symmetricLaws X Y) = 𝟙 (X ⊠ Y) := by
  unfold tensorSwap
  apply reindex_dagger

@[simp] theorem dagger_tensorSwap_mul (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    dagger (tensorSwap symmetricLaws X Y) ≫ tensorSwap symmetricLaws X Y = 𝟙 (Y ⊠ X) := by
  unfold tensorSwap
  apply dagger_reindex

@[simp] theorem tensorAssoc_dagger (X Y V : BUSum.{w} bordisms partitionFunction traceFolds) :
    tensorAssoc symmetricLaws X Y V ≫ dagger (tensorAssoc symmetricLaws X Y V) = 𝟙 ((X ⊠ Y) ⊠ V) := by
  unfold tensorAssoc
  apply reindex_dagger

@[simp] theorem dagger_tensorAssoc_mul (X Y V : BUSum.{w} bordisms partitionFunction traceFolds) :
    dagger (tensorAssoc symmetricLaws X Y V) ≫ tensorAssoc symmetricLaws X Y V = 𝟙 (X ⊠ Y ⊠ V) := by
  unfold tensorAssoc
  apply dagger_reindex

end Wormholes.TracePairingData.BUSum

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)
  {X X' Y Y' V V' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem assoc_support (X Y V : CBU.{w} bordisms partitionFunction traceFolds) :
    ((X ⊠ Y) ⊠ V).projector ≫ BUSum.tensorAssoc symmetricLaws X.ambient Y.ambient V.ambient =
      BUSum.tensorAssoc symmetricLaws X.ambient Y.ambient V.ambient ≫ (X ⊠ Y ⊠ V).projector := by
  dsimp only [tensor]
  exact BUSum.tensorAssoc_natural symmetricLaws X.projector Y.projector V.projector

def tensorSwap (X Y : CBU.{w} bordisms partitionFunction traceFolds) : X ⊠ Y ≅ Y ⊠ X :=
  restrictUnitary (X := X ⊠ Y) (Y := Y ⊠ X)
    (BUSum.tensorSwap symmetricLaws X.ambient Y.ambient)
    (BUSum.tensorSwap_dagger symmetricLaws X.ambient Y.ambient)
    (BUSum.dagger_tensorSwap_mul symmetricLaws X.ambient Y.ambient)
    (BUSum.tensorSwap_natural symmetricLaws X.projector Y.projector)

def tensorAssoc (X Y V : CBU.{w} bordisms partitionFunction traceFolds) : (X ⊠ Y) ⊠ V ≅ X ⊠ Y ⊠ V :=
  restrictUnitary (X := (X ⊠ Y) ⊠ V) (Y := X ⊠ Y ⊠ V)
    (BUSum.tensorAssoc symmetricLaws X.ambient Y.ambient V.ambient)
    (BUSum.tensorAssoc_dagger symmetricLaws X.ambient Y.ambient V.ambient)
    (BUSum.dagger_tensorAssoc_mul symmetricLaws X.ambient Y.ambient V.ambient)
    (assoc_support symmetricLaws X Y V)

theorem tensorSwap_unitary (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (tensorSwap symmetricLaws X Y).inv = dagger (tensorSwap symmetricLaws X Y).hom := rfl

theorem tensorAssoc_unitary (X Y V : CBU.{w} bordisms partitionFunction traceFolds) :
    (tensorAssoc symmetricLaws X Y V).inv = dagger (tensorAssoc symmetricLaws X Y V).hom := rfl

theorem ambient_tensorSwap (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    AmbientMap (tensorSwap symmetricLaws X Y).hom (BUSum.tensorSwap symmetricLaws X.ambient Y.ambient) :=
  ⟨rfl, BUSum.tensorSwap_natural symmetricLaws X.projector Y.projector⟩

theorem ambient_tensorAssoc (X Y V : CBU.{w} bordisms partitionFunction traceFolds) :
    AmbientMap (tensorAssoc symmetricLaws X Y V).hom (BUSum.tensorAssoc symmetricLaws X.ambient Y.ambient
      V.ambient) :=
  ⟨rfl, assoc_support symmetricLaws X Y V⟩

theorem AmbientMap.self (f : X ⟶ Y) : AmbientMap f f.val :=
  ⟨(source_support f).symm, (target_support f).symm⟩

theorem tensorSwap_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊠ₘ g) ≫ (tensorSwap symmetricLaws X' Y').hom = (tensorSwap symmetricLaws X Y).hom ≫ (g ⊠ₘ f) := by
  have l := (AmbientMap.self f).tensor (AmbientMap.self g) symmetricLaws.ketBoundaryIsos.partialComposition
    cylinders symmetricLaws.tensorGlue
  have r := (AmbientMap.self g).tensor (AmbientMap.self f) symmetricLaws.ketBoundaryIsos.partialComposition
    cylinders symmetricLaws.tensorGlue
  exact (l.comp (ambient_tensorSwap symmetricLaws X' Y')).eq ((ambient_tensorSwap symmetricLaws X Y).comp r)
    (BUSum.tensorSwap_natural symmetricLaws f.val g.val)

theorem tensorAssoc_natural (f : X ⟶ X') (g : Y ⟶ Y') (h : V ⟶ V') :
    ((f ⊠ₘ g) ⊠ₘ h) ≫ (tensorAssoc symmetricLaws X' Y' V').hom =
      (tensorAssoc symmetricLaws X Y V).hom ≫ (f ⊠ₘ g ⊠ₘ h) := by
  have fg := (AmbientMap.self f).tensor (AmbientMap.self g) symmetricLaws.ketBoundaryIsos.partialComposition
    cylinders symmetricLaws.tensorGlue
  have gh := (AmbientMap.self g).tensor (AmbientMap.self h) symmetricLaws.ketBoundaryIsos.partialComposition
    cylinders symmetricLaws.tensorGlue
  have l := fg.tensor (AmbientMap.self h) symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.tensorGlue
  have r := (AmbientMap.self f).tensor gh symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.tensorGlue
  exact (l.comp (ambient_tensorAssoc symmetricLaws X' Y' V')).eq ((ambient_tensorAssoc symmetricLaws X Y
    V).comp r)
    (BUSum.tensorAssoc_natural symmetricLaws f.val g.val h.val)

end Wormholes.TracePairingData.CBU
