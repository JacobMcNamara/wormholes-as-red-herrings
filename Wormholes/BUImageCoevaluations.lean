module

public import Wormholes.BUImageTensor
public import Wormholes.BUSingletonUnit
public import Wormholes.ConjugateEquations

/-!
# The maps coev_X and ev_X† on the image X of a projector

Use the canonical unitary isomorphisms for the empty manifold and the
disjoint union to regard these maps as morphisms of 𝒞_BU. Their squared
norms both equal the squared Hilbert–Schmidt norm of the projector.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X X' Y Y' : ProjectorImage bordisms partitionFunction traceFolds}

theorem imageMap_smul (c : ℂ) (f : X ⟶ Y) :
    imageMap.{w} (c • f) = c • imageMap.{w} f :=
  map_smul (imageHomEquiv.{w} X Y) c f

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

section State

variable (a : identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.prod X Y)

/-- Transport a preparation to the two separate projection images. -/
def projectedState : tensorUnit.{w} spatial partitionFunction traceFolds ⟶ ofProjector X ⊠ ofProjector Y :=
  (imageUnit spatial partitionFunction traceFolds).hom ≫ imageMap a ≫ (imageTensor symmetricLaws X Y).inv

theorem projectedState_map :
    projectedState.{w} symmetricLaws a ≫ (imageTensor symmetricLaws X Y).hom =
      (imageUnit spatial partitionFunction traceFolds).hom ≫ imageMap a := by
  rw [projectedState, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem projectedState_dagger_map :
    dagger (projectedState.{w} symmetricLaws a) ≫ (imageUnit spatial partitionFunction traceFolds).hom =
      (imageTensor symmetricLaws X Y).hom ≫ imageMap (imageDagger partitionFunction traceFolds a) := by
  rw [projectedState, dagger_comp, dagger_comp, ← imageUnit_unitary,
    imageTensor_unitary, dagger_dagger, imageMap_dagger, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem projectedState_comp (k : symmetricLaws.prod X Y ⟶ symmetricLaws.prod X' Y') :
    projectedState.{w} symmetricLaws (a ≫ k) =
      projectedState symmetricLaws a ≫ (imageTensor symmetricLaws X Y).hom ≫
        imageMap k ≫ (imageTensor symmetricLaws X' Y').inv := by
  rw [← Category.assoc, projectedState_map, Category.assoc, projectedState,
    imageMap_comp, Category.assoc]

theorem projectedState_tensorMap (f : X ⟶ X') (g : Y ⟶ Y') :
    projectedState.{w} symmetricLaws (a ≫ symmetricLaws.tensorMap f g) =
      projectedState symmetricLaws a ≫ (imageMap f ⊠ₘ imageMap g) := by
  apply (cancel_mono (imageTensor symmetricLaws X' Y').hom).mp
  rw [projectedState_map, imageMap_comp, Category.assoc, imageTensor_natural,
    ← Category.assoc (projectedState symmetricLaws a), projectedState_map, Category.assoc]

/-- A scalar pairing of preparations is unchanged by the two unitary comparisons. -/
theorem projectedState_pairing (b : identityProjector partitionFunction traceFolds spatial.empty ⟶
    symmetricLaws.prod X Y)
    {c : ℂ} (h : a ≫ imageDagger partitionFunction traceFolds b = c • 𝟙 (identityProjector partitionFunction
      traceFolds spatial.empty)) :
    projectedState.{w} symmetricLaws a ≫ dagger (projectedState symmetricLaws b) =
      c • 𝟙 (tensorUnit spatial partitionFunction traceFolds) := by
  apply (cancel_mono (imageUnit spatial partitionFunction traceFolds).hom).mp
  rw [Category.assoc, projectedState_dagger_map, ← Category.assoc, projectedState_map,
    Category.assoc, ← imageMap_comp, h, imageMap_smul, imageMap_id,
    Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

end State

theorem projectedState_smul (c : ℂ) (a : identityProjector partitionFunction traceFolds spatial.empty ⟶
    symmetricLaws.prod X Y) :
    projectedState.{w} symmetricLaws (c • a) = c • projectedState.{w} symmetricLaws a := by
  rw [projectedState, imageMap_smul, Linear.smul_comp, Linear.comp_smul, projectedState]

/-- The original folded identity ket on the two projection images. -/
def projectedCoev (x : X.HSProjector) :
    tensorUnit.{w} spatial partitionFunction traceFolds ⟶ ofProjector X ⊠ ofProjector (symmetricLaws.dualObj
      x) :=
  projectedState symmetricLaws (symmetricLaws.coev x)

/-- The companion preparation uses the twist on the dual leg and the geometric swap. -/
def projectedEvAdjoint (twistLaws : boundaryOps.TwistLaws) (x : X.HSProjector) :
    tensorUnit.{w} spatial partitionFunction traceFolds ⟶ ofProjector (symmetricLaws.dualObj x) ⊠ ofProjector
      X :=
  projectedState symmetricLaws (symmetricLaws.evAdjoint x twistLaws)

theorem projectedCoev_pairing (x : X.HSProjector) :
    projectedCoev.{w} symmetricLaws x ≫ dagger (projectedCoev symmetricLaws x) =
      ((‖x.ket‖ ^ 2 : ℝ) : ℂ) • 𝟙 (tensorUnit spatial partitionFunction traceFolds) :=
  projectedState_pairing symmetricLaws (symmetricLaws.coev x) (symmetricLaws.coev x)
    (symmetricLaws.coev_pairing x)

theorem projectedEvAdjoint_pairing (twistLaws : boundaryOps.TwistLaws) (x : X.HSProjector) :
    projectedEvAdjoint.{w} symmetricLaws twistLaws x ≫ dagger (projectedEvAdjoint symmetricLaws twistLaws x) =
      ((‖x.ket‖ ^ 2 : ℝ) : ℂ) • 𝟙 (tensorUnit spatial partitionFunction traceFolds) :=
  projectedState_pairing symmetricLaws (symmetricLaws.evAdjoint x twistLaws)
    (symmetricLaws.evAdjoint x twistLaws) (symmetricLaws.evAdjoint_pairing x twistLaws)

end Wormholes.TracePairingData.CBU
