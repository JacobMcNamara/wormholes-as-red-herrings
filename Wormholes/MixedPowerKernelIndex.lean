module

public import Wormholes.MixedPowerKernel
public import Wormholes.DualizeTensorFactorEvaluation
public import Wormholes.DualizeTensorFactorComposition
public import Wormholes.MorphismSlide

/-!
# A pair of adjoint operations at all positive and negative degrees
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


/-- An index of the positive kernel. It records the two degrees,
a morphism f : μ^⊗n ⟶ μ^⊗a ⊗ O and a coordinate vector p. -/
structure MixedPowerKernelIndex (O : ProjectorImage bordisms partitionFunction traceFolds) where
  outputPower : ℕ
  inputPower : ℕ
  morphism : symmetricLaws.powerObj sectors i inputPower ⟶ symmetricLaws.prod (symmetricLaws.powerObj sectors
    i outputPower) O
  coefficients : PowerBasisIndex (sectors.d cylinders i) inputPower × PowerBasisIndex (sectors.d cylinders
    i) outputPower → ℂ

variable {O : ProjectorImage bordisms partitionFunction traceFolds} (o : O.HSProjector)
  (T : ∀ d, sectors.Resolution (symmetricLaws.mixedPower sectors i d)) (resolution : sectors.Resolution O)

def stateTest (z : symmetricLaws.MixedPowerKernelIndex sectors i O) : symmetricLaws.MixedPowerTest sectors i T
    (resolution.decomposition.Ix cylinders) where
  label := (z.outputPower,z.inputPower)
  matrix := resolution.decomposition.operator cylinders (T (z.outputPower,z.inputPower)).decomposition
    (symmetricLaws.mixedPowerMorphism sectors i o z.outputPower z.inputPower z.morphism)
  vector := z.coefficients

variable (r : symmetricLaws.prod (sectors.rep i) O ⟶ O) (w : Fin (sectors.d cylinders i) → ℂ)

def stateFirst (z : symmetricLaws.MixedPowerKernelIndex sectors i O) : symmetricLaws.MixedPowerKernelIndex
    sectors i O where
  outputPower := z.outputPower
  inputPower := z.inputPower+1
  morphism := symmetricLaws.powerFirst sectors i o z.outputPower z.inputPower r z.morphism
  coefficients := mixedInsertVector (symmetricLaws.sign twistLaws sectors i)
    (sectors.d cylinders i) z.outputPower z.inputPower w z.coefficients

def stateSecond (z : symmetricLaws.MixedPowerKernelIndex sectors i O) : symmetricLaws.MixedPowerKernelIndex
    sectors i O where
  outputPower := z.outputPower+1
  inputPower := z.inputPower
  morphism := symmetricLaws.powerSecond sectors i o z.outputPower z.inputPower r z.morphism
  coefficients := mixedInsertDualVector (symmetricLaws.sign twistLaws sectors i)
    (sectors.d cylinders i) z.outputPower z.inputPower w z.coefficients

set_option maxHeartbeats 1200000 in
theorem mixedPowerIndex_slide (z z' : symmetricLaws.MixedPowerKernelIndex sectors i O) :
    (symmetricLaws.mixedPowerMatrices sectors unitorLaws twistLaws i tri hi hc hp hh T).Slide
      (symmetricLaws.stateTest sectors i o T resolution (symmetricLaws.stateFirst sectors twistLaws i o r w z))
      (symmetricLaws.stateTest sectors i o T resolution z') (symmetricLaws.stateTest sectors i o T resolution z)
      (symmetricLaws.stateTest sectors i o T resolution (symmetricLaws.stateSecond sectors twistLaws i o r
        w z')) := by
  obtain ⟨a,n,f,p⟩ := z
  obtain ⟨b,m,g,s⟩ := z'
  exact (symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).slide_of_eval
    cylinders (symmetricLaws.integralSectorDimensions sectors) T
    (a,n+1) (b,m) (a,n) (b+1,m)
    (mixedPowerTranspose (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) a b n m)
    (symmetricLaws.dualizeTensorFactor sectors unitorLaws i a b n m)
    (symmetricLaws.dualizeTensorFactor_eval sectors unitorLaws twistLaws i tri hi hc hp hh T a b n m)
    (mixedPowerTranspose_pairing _ (symmetricLaws.sign_sq twistLaws sectors i) _ _ _ _ _)
    resolution _ _ _ _ _ _ _ _
    (symmetricLaws.dualizeTensorFactor_product sectors unitorLaws i o (symmetricLaws.headCoherence_of_hexagon
      unitorLaws tri hp hh) hi hc a b n m r f g)
    (fun M => mixedPowerTranspose_vector _ (symmetricLaws.sign_sq twistLaws sectors i) _ _ _ _ _ M p s w)

theorem mixedPowerIndex_adjoint (z z' : symmetricLaws.MixedPowerKernelIndex sectors i O) :
    (symmetricLaws.mixedPowerMatrices sectors unitorLaws twistLaws i tri hi hc hp hh T).kernel
      (symmetricLaws.stateTest sectors i o T resolution (symmetricLaws.stateFirst sectors twistLaws i o r w z))
      (symmetricLaws.stateTest sectors i o T resolution z') =
    (symmetricLaws.mixedPowerMatrices sectors unitorLaws twistLaws i tri hi hc hp hh T).kernel
      (symmetricLaws.stateTest sectors i o T resolution z)
      (symmetricLaws.stateTest sectors i o T resolution (symmetricLaws.stateSecond sectors twistLaws i o r
        w z')) :=
  (symmetricLaws.mixedPowerMatrices sectors unitorLaws twistLaws i tri hi hc hp hh T).kernel_of_slide
    (symmetricLaws.mixedPowerIndex_slide sectors unitorLaws twistLaws i tri hi hc hp hh o T resolution r w z z')


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
