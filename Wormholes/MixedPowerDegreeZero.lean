module

public import Wormholes.MixedPowerKernelIndex
public import Wormholes.PartialDualityCylinders

/-!
# A normalized starting state and the source cylinder hypothesis
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)
  (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hc : ∀ a b, symmetricLaws.DualityTensorIdentity (symmetricLaws.powerHSProjector sectors i a)
    (symmetricLaws.powerHSProjector sectors i b))
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))


open MatrixDiagrams

def emptyState : symmetricLaws.MixedPowerKernelIndex sectors i (symmetricLaws.mixedPower sectors i (0,0)) where
  outputPower := 0
  inputPower := 0
  morphism := (symmetricLaws.mixedPowerMorphism sectors i (symmetricLaws.mixedPowerHSProjector sectors i
    (0,0)) 0 0).symm (𝟙 _)
  coefficients := fun _ => 1

variable (T : ∀ d, sectors.Resolution (symmetricLaws.mixedPower sectors i d))

theorem stateTest_empty :
    symmetricLaws.stateTest sectors i (symmetricLaws.mixedPowerHSProjector sectors i (0,0)) T (T (0,0))
      (symmetricLaws.emptyState sectors i) =
      symmetricLaws.mixedDegreeZero sectors i T := by
  simp only [stateTest, emptyState, mixedDegreeZero]
  have he : (T (0,0)).decomposition.operator cylinders (T (0,0)).decomposition (𝟙 _) =
      (1 : Matrix ((T (0,0)).decomposition.Ix cylinders) ((T (0,0)).decomposition.Ix cylinders) ℂ) :=
    (T (0,0)).decomposition.operator_id cylinders
  have h := (symmetricLaws.mixedPowerMorphism sectors i (symmetricLaws.mixedPowerHSProjector sectors i
    (0,0)) 0 0).apply_symm_apply (𝟙 _)
  exact congrArg (fun M => (⟨(0,0),M,fun _ => 1⟩ : symmetricLaws.MixedPowerTest sectors i T ((T
    (0,0)).decomposition.Ix cylinders)))
    ((congrArg ((T (0,0)).decomposition.operator cylinders (T (0,0)).decomposition) h).trans he)

theorem emptyState_normalized :
    let x := symmetricLaws.stateTest sectors i (symmetricLaws.mixedPowerHSProjector sectors i (0,0)) T (T
      (0,0)) (symmetricLaws.emptyState sectors i)
    ((symmetricLaws.mixedPowerMatrices sectors unitorLaws twistLaws i tri hi hc hp hh T).kernel x x).re = 1 := by
  dsimp only
  rw [symmetricLaws.stateTest_empty, ← pairing_term]
  exact symmetricLaws.mixedPower_degreeZero sectors unitorLaws twistLaws i tri hi hc hp hh T

include hi hh in
theorem powerDualityTensorIdentity
    (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C) (a b : ℕ) :
    symmetricLaws.DualityTensorIdentity (symmetricLaws.powerHSProjector sectors i a)
      (symmetricLaws.powerHSProjector sectors i b) :=
  symmetricLaws.dualityTensorIdentity_of_cylinder _ _ hi hh (fun B => hs _ B _)


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
