module

public import Wormholes.BUImageAssoc
public import Wormholes.BUImageUnit
public import Wormholes.BUImageCoevaluations
public import Wormholes.GeometricCoherence

/-!
# The two conjugate equations inside the baby universe category

Compare the diagram at each stage of the contraction with the one on
morphisms in the double commutant supported on the given projections. The comparison at either end is the identity.
The exchange formula keeps the factor of θ.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

variable (C : boundaryOps.FaithfulCarrier) (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
  boundaryOps.TwistLaws)

include C in
theorem swap_empty_unit (A : Obj) :
    boundaryOps.comp (boundaryOps.swap spatial.empty A) (boundaryOps.unitL A) = boundaryOps.unitR A := by
  apply C.ext
  intro x
  simp [C.comp, C.unitL, C.unitR]

theorem insertL_square (a : A.HSProjector) :
    ProjectionSquare (𝟙 (ofProjector.{w} A))
      (pairComparison symmetricLaws (imageUnit spatial partitionFunction traceFolds).hom (𝟙 (ofProjector A)))
      (insertL symmetricLaws unitorLaws (ofProjector A)).hom (symmetricLaws.unitLIso a unitorLaws).hom := by
  rw [ProjectionSquare, Category.id_comp]
  exact projection_insertL symmetricLaws unitorLaws a

theorem insertR_square (a : A.HSProjector) :
    ProjectionSquare (𝟙 (ofProjector.{w} A))
      (pairComparison symmetricLaws (𝟙 (ofProjector A)) (imageUnit spatial partitionFunction traceFolds).hom)
      (insertR symmetricLaws unitorLaws (ofProjector A)).hom (symmetricLaws.unitRIso a unitorLaws).hom := by
  rw [ProjectionSquare, Category.id_comp]
  exact projection_insertR symmetricLaws unitorLaws a

theorem state_square (f : identityProjector partitionFunction traceFolds spatial.empty ⟶
    symmetricLaws.prod A B) :
    ProjectionSquare (imageUnit.{w} spatial partitionFunction traceFolds).hom (imageTensor symmetricLaws A B).hom
      (projectedState symmetricLaws f) f :=
  projectedState_map symmetricLaws f

theorem state_dagger_square (f : identityProjector partitionFunction traceFolds spatial.empty ⟶
    symmetricLaws.prod A B) :
    ProjectionSquare (imageTensor.{w} symmetricLaws A B).hom (imageUnit spatial partitionFunction traceFolds).hom
      (dagger (projectedState symmetricLaws f)) (imageDagger partitionFunction traceFolds f) :=
  projectedState_dagger_map symmetricLaws f

theorem projectedState_swap (a : A.HSProjector) (b : B.HSProjector)
    (f : identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.prod A B) :
    projectedState.{w} symmetricLaws (f ≫ (symmetricLaws.swapIso a b).hom) =
      projectedState symmetricLaws f ≫ (tensorSwap symmetricLaws (ofProjector A) (ofProjector B)).hom := by
  apply (cancel_mono (imageTensor symmetricLaws B A).hom).mp
  exact (projectedState_map symmetricLaws _).trans ((state_square symmetricLaws f).comp (projection_swap
    symmetricLaws a b)).symm

theorem projectedEvAdjoint_scalar (a : A.HSProjector) (h : A.IsMinimal) :
    projectedEvAdjoint.{w} symmetricLaws twistLaws a = symmetricLaws.parityOf twistLaws A h •
      (projectedCoev symmetricLaws a ≫ (tensorSwap symmetricLaws (ofProjector A)
        (ofProjector (symmetricLaws.dualObj a))).hom) := by
  rw [projectedEvAdjoint, symmetricLaws.evAdjoint_scalar a twistLaws h, projectedState_smul, projectedState_swap]
  rfl

include C

theorem projected_snake_source (a : A.HSProjector) :
    (insertR symmetricLaws unitorLaws (ofProjector.{w} A)).hom ≫
      (𝟙 (ofProjector A) ⊠ₘ projectedEvAdjoint symmetricLaws twistLaws a) ≫
      (tensorAssoc symmetricLaws (ofProjector A) (ofProjector (symmetricLaws.dualObj a)) (ofProjector A)).inv ≫
      (dagger (projectedCoev symmetricLaws a) ⊠ₘ 𝟙 (ofProjector A)) ≫
      (insertL symmetricLaws unitorLaws (ofProjector A)).inv = 𝟙 _ := by
  have i := ProjectionSquare.identity (𝟙 (ofProjector.{w} A))
  have b := ProjectionSquare.tensor symmetricLaws i (state_square symmetricLaws (symmetricLaws.evAdjoint a
    twistLaws))
  have e := ProjectionSquare.tensor symmetricLaws (state_dagger_square symmetricLaws (symmetricLaws.coev a)) i
  have r := (insertR_square symmetricLaws unitorLaws a).comp (b.comp
    ((projection_assoc symmetricLaws a (symmetricLaws.dualHSProjector a) a).inv.comp (e.comp
      (insertL_square symmetricLaws unitorLaws a).inv)))
  exact r.endomorphism (symmetricLaws.snake_source a unitorLaws twistLaws (swap_empty_unit C))

theorem projected_snake_dual (a : A.HSProjector) :
    (insertL symmetricLaws unitorLaws (ofProjector.{w} (symmetricLaws.dualObj a))).hom ≫
      (projectedEvAdjoint symmetricLaws twistLaws a ⊠ₘ 𝟙 (ofProjector (symmetricLaws.dualObj a))) ≫
      (tensorAssoc symmetricLaws (ofProjector (symmetricLaws.dualObj a)) (ofProjector A)
        (ofProjector (symmetricLaws.dualObj a))).hom ≫
      (𝟙 (ofProjector (symmetricLaws.dualObj a)) ⊠ₘ dagger (projectedCoev symmetricLaws a)) ≫
      (insertR symmetricLaws unitorLaws (ofProjector (symmetricLaws.dualObj a))).inv = 𝟙 _ := by
  have i := ProjectionSquare.identity (𝟙 (ofProjector.{w} (symmetricLaws.dualObj a)))
  have b := ProjectionSquare.tensor symmetricLaws (state_square symmetricLaws (symmetricLaws.evAdjoint a
    twistLaws)) i
  have e := ProjectionSquare.tensor symmetricLaws i (state_dagger_square symmetricLaws (symmetricLaws.coev a))
  have r := (insertL_square symmetricLaws unitorLaws (symmetricLaws.dualHSProjector a)).comp (b.comp
    ((projection_assoc symmetricLaws (symmetricLaws.dualHSProjector a) a (symmetricLaws.dualHSProjector a)).comp
      (e.comp (insertR_square symmetricLaws unitorLaws (symmetricLaws.dualHSProjector a)).inv)))
  exact r.endomorphism (symmetricLaws.snake_dual a unitorLaws twistLaws (swap_empty_unit C) C.swap_invol)

end Wormholes.TracePairingData.CBU
