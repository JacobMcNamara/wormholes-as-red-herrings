module

public import Wormholes.BUBarMonoidal
public import Wormholes.BUGeometricDoubleTensor
public import Wormholes.BUDoubleCoherence

/-!
# Monoidality of both double identifications on the completion

The geometric unit equation comes from the dual of the finite tensor unit.
The tensor equation is the extension of the finite dagger comparison.
The symmetric identification is obtained by composing with the completed twist.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 21000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap

local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws


local notation "𝕋" => tensorPresentation symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
local notation "𝔅" => barFunctor symmetricLaws boundaryGeometry.unitorLaws

variable (h : boundaryGeometry.ConjugationLaws symmetricLaws.glue.conj) (b : h.KetLaws)

local notation "Φ" => barTensorIso symmetricLaws boundaryGeometry.unitorLaws h.conjugationTensorator
  (fun f g => h.monoidal f g)

attribute [local irreducible] barTensorIso barUnitIso

variable (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

theorem geometricBarSquare_monoidal :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := geometricBarMonoidal.{w} symmetricLaws boundaryGeometry h b partitionFunction traceFolds
    (geometricBarSquare.{w} symmetricLaws boundaryGeometry.unitorLaws (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)).hom.IsMonoidal :=
  (𝕋).double_isMonoidal 𝔅 (geometricBarMonoidal symmetricLaws boundaryGeometry h b partitionFunction traceFolds)
    (geometricBarSquare symmetricLaws boundaryGeometry.unitorLaws).hom (geometricBarComponent symmetricLaws
      boundaryGeometry.unitorLaws)
    (barUnitIso symmetricLaws boundaryGeometry partitionFunction traceFolds).hom (fun X Y => (Φ X Y).hom)
    (fun _ => by rfl) (geometricBar_ε symmetricLaws boundaryGeometry h b partitionFunction traceFolds)
      (geometricBar_μ symmetricLaws boundaryGeometry h b)
    (geometricBarComponent_unit symmetricLaws boundaryGeometry partitionFunction traceFolds)
      (tensorDoublePath_of_ketLaws symmetricLaws boundaryGeometry h b)

variable {partitionFunction traceFolds}

theorem symmetricBarSquare_monoidal (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := geometricBarMonoidal.{w} symmetricLaws boundaryGeometry h b partitionFunction traceFolds
    (symmetricBarSquare.{w} symmetricLaws boundaryGeometry sectors).hom.IsMonoidal := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := geometricBarMonoidal.{w} symmetricLaws boundaryGeometry h b partitionFunction traceFolds
  let _ := completedTwistIso_monoidal.{w} symmetricLaws boundaryGeometry sectors
  let _ := geometricBarSquare_monoidal.{w} symmetricLaws boundaryGeometry h b partitionFunction traceFolds
  exact NatTrans.IsMonoidal.comp (completedTwistIso symmetricLaws boundaryGeometry sectors).hom
    (geometricBarSquare symmetricLaws boundaryGeometry.unitorLaws).hom

end Wormholes.TracePairingData.CBU
