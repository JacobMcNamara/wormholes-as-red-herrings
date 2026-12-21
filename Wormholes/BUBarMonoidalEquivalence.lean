module

public import Wormholes.BUAdjunctionMonoidal
public import Wormholes.BUBarDoubleMonoidal

/-!
# Conjugation as a monoidal self-equivalence of 𝒞_BU

In both directions use conjugation with the tensor comparison
induced by disjoint union. The units X → X̄̄ of the two equivalences
differ by the twist. Their inverses are the corresponding counits.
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

local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws

local notation "𝔅" => barFunctor symmetricLaws boundaryGeometry.unitorLaws

variable (h : boundaryGeometry.ConjugationLaws symmetricLaws.glue.conj) (b : h.KetLaws)


attribute [local irreducible] barTensorIso barUnitIso geometricBarComponent

def equivalenceOfInvolution {K : Type*} [Category* K] (T : K ⥤ K)
    (e : 𝟭 K ≅ T ⋙ T) (hc : ∀ X, T.map (e.hom.app X) = e.hom.app (T.obj X)) :
    K ≌ K where
  functor := T
  inverse := T
  unitIso := e
  counitIso := e.symm
  functor_unitIso_comp X := by
    rw [hc]
    exact e.hom_inv_id_app (T.obj X)

def symmetricBarEquivalence (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) :
    CBU.{w} bordisms partitionFunction traceFolds ≌ CBU.{w} bordisms partitionFunction traceFolds :=
  equivalenceOfInvolution 𝔅 (symmetricBarSquare symmetricLaws boundaryGeometry sectors) (by
    intro X
    exact (congrArg (barMap symmetricLaws boundaryGeometry.unitorLaws)
      (symmetricBarComponent_eq symmetricLaws boundaryGeometry sectors X).symm).trans
      ((symmetricBarSquare_coherent symmetricLaws boundaryGeometry sectors X).trans (symmetricBarComponent_eq
        symmetricLaws boundaryGeometry sectors (conjugateObj X))))

theorem geometricBarEquivalence_monoidal (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    let e := geometricBarEquivalence.{w} symmetricLaws boundaryGeometry (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds)
    letI : e.functor.Monoidal := geometricBarMonoidal symmetricLaws boundaryGeometry h b partitionFunction
      traceFolds
    letI : e.inverse.Monoidal := geometricBarMonoidal symmetricLaws boundaryGeometry h b partitionFunction
      traceFolds
    e.IsMonoidal := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let e := geometricBarEquivalence.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ : e.functor.Monoidal := geometricBarMonoidal symmetricLaws boundaryGeometry h b partitionFunction
    traceFolds
  let _ : e.inverse.Monoidal := geometricBarMonoidal symmetricLaws boundaryGeometry h b partitionFunction
    traceFolds
  exact equivalence_monoidal_of_unit e (geometricBarSquare_monoidal symmetricLaws boundaryGeometry h b
    partitionFunction traceFolds)

theorem symmetricBarEquivalence_monoidal (sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    let e := symmetricBarEquivalence.{w} symmetricLaws boundaryGeometry sectors
    letI : e.functor.Monoidal := geometricBarMonoidal symmetricLaws boundaryGeometry h b partitionFunction
      traceFolds
    letI : e.inverse.Monoidal := geometricBarMonoidal symmetricLaws boundaryGeometry h b partitionFunction
      traceFolds
    e.IsMonoidal := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let e := symmetricBarEquivalence.{w} symmetricLaws boundaryGeometry sectors
  let _ : e.functor.Monoidal := geometricBarMonoidal symmetricLaws boundaryGeometry h b partitionFunction
    traceFolds
  let _ : e.inverse.Monoidal := geometricBarMonoidal symmetricLaws boundaryGeometry h b partitionFunction
    traceFolds
  exact equivalence_monoidal_of_unit e (symmetricBarSquare_monoidal symmetricLaws boundaryGeometry h b sectors)

end Wormholes.TracePairingData.CBU
