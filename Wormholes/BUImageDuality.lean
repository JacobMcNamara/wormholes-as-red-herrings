module

public import Wormholes.BUMonoidal
public import Wormholes.BUDaggerSnakes
public import Wormholes.BUImageConjugateEquations
public import Wormholes.TensorPresentationPair
public import Wormholes.BUBarSector

/-!
# The conjugate equations for the image of a Hilbert–Schmidt projector

For X with dual X̄ we have two pairings. The pairing of X with X̄
uses coev_X and ev_X from (8.9). The pairing in the opposite order
uses ev_X† and coev_X†. The unit object is the empty manifold.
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
  (symmetricLaws : boundaryOps.SymmetricLaws) (C : boundaryOps.FaithfulCarrier) (unitorLaws :
    boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

@[instance_reducible] def pairOfSnakes
    (b : tensorUnit spatial partitionFunction traceFolds ⟶ Y ⊠ X) (e : X ⊠ Y ⟶
      tensorUnit spatial partitionFunction traceFolds)
    (hs : (insertR symmetricLaws unitorLaws X).hom ≫ (𝟙 X ⊠ₘ b) ≫ (tensorAssoc symmetricLaws X Y X).inv ≫
      (e ⊠ₘ 𝟙 X) ≫ (insertL symmetricLaws unitorLaws X).inv = 𝟙 X)
    (hd : (insertL symmetricLaws unitorLaws Y).hom ≫ (b ⊠ₘ 𝟙 Y) ≫ (tensorAssoc symmetricLaws Y X Y).hom ≫
      (𝟙 Y ⊠ₘ e) ≫ (insertR symmetricLaws unitorLaws Y).inv = 𝟙 Y) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    ExactPairing Y X := by
  refine (tensorPresentation symmetricLaws C unitorLaws).pairing (X := X) (Y := Y) ?_ ?_ ?_ ?_
  · dsimp only [tensorPresentation]
    exact b
  · dsimp only [tensorPresentation]
    exact e
  · dsimp only [tensorPresentation]
    exact hs
  · dsimp only [tensorPresentation]
    exact hd

/-- ev_X† and coev_X† for the pairing of X̄ with X. -/
@[instance_reducible] def imageLeftPair (a : A.HSProjector) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    ExactPairing (ofProjector.{w} (symmetricLaws.dualObj a)) (ofProjector A) :=
  pairOfSnakes symmetricLaws C unitorLaws (projectedEvAdjoint symmetricLaws twistLaws a)
    (dagger (projectedCoev symmetricLaws a))
    (projected_snake_source symmetricLaws C unitorLaws twistLaws a) (projected_snake_dual symmetricLaws C
      unitorLaws twistLaws a)

/-- coev_X and ev_X for the pairing of X with X̄. -/
@[instance_reducible] def imageRightPair (a : A.HSProjector) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    ExactPairing (ofProjector.{w} A) (ofProjector (symmetricLaws.dualObj a)) := by
  have hs := dagger_snake_dual symmetricLaws unitorLaws (projectedEvAdjoint.{w} symmetricLaws twistLaws a)
    (dagger (projectedCoev symmetricLaws a)) (projected_snake_dual symmetricLaws C unitorLaws twistLaws a)
  have hd := dagger_snake_source symmetricLaws unitorLaws (projectedEvAdjoint.{w} symmetricLaws twistLaws a)
    (dagger (projectedCoev symmetricLaws a)) (projected_snake_source symmetricLaws C unitorLaws twistLaws a)
  rw [dagger_dagger] at hs hd
  exact pairOfSnakes symmetricLaws C unitorLaws (projectedCoev symmetricLaws a)
    (dagger (projectedEvAdjoint symmetricLaws twistLaws a)) hs hd

theorem imageRightPair_coev (a : A.HSProjector) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (imageRightPair.{w} symmetricLaws C unitorLaws twistLaws a).coevaluation' =
      projectedCoev symmetricLaws a := rfl

theorem imageLeftPair_coev (a : A.HSProjector) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (imageLeftPair.{w} symmetricLaws C unitorLaws twistLaws a).coevaluation' =
      projectedEvAdjoint symmetricLaws twistLaws a := rfl

theorem imageRightPair_ev (a : A.HSProjector) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (imageRightPair.{w} symmetricLaws C unitorLaws twistLaws a).evaluation' =
      dagger (projectedEvAdjoint symmetricLaws twistLaws a) := rfl

theorem imageLeftPair_ev (a : A.HSProjector) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (imageLeftPair.{w} symmetricLaws C unitorLaws twistLaws a).evaluation' =
      dagger (projectedCoev symmetricLaws a) := rfl

/-- Transport on the object by the equality of the two support projections. -/
@[instance_reducible] def imageBarPair (a : A.HSProjector) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    ExactPairing (ofProjector.{w} A) (barObject symmetricLaws unitorLaws (ofProjector A)) := by
  rw [barObject_ofProjector symmetricLaws unitorLaws a]
  exact imageRightPair symmetricLaws C unitorLaws twistLaws a

@[instance_reducible] def barProjectionPair (a : A.HSProjector) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    ExactPairing (barObject symmetricLaws unitorLaws (ofProjector.{w} A)) (ofProjector A) := by
  rw [barObject_ofProjector symmetricLaws unitorLaws a]
  exact imageLeftPair symmetricLaws C unitorLaws twistLaws a

end Wormholes.TracePairingData.CBU
