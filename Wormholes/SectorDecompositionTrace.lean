module

public import Wormholes.HSProjectorOperations
public import Wormholes.SectorDecompositionMatrices

/-!
# Trace pairings in finite direct sum decompositions

On a resolved source the Hilbert inner product of two supported kets
is the Hilbert–Schmidt pairing of their matrices. With one arrow in the
reverse direction this gives the bilinear trace of a composition.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.SectorRepresentatives.Resolution

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    {X Y : ProjectorImage bordisms partitionFunction traceFolds}
  (resolution : sectors.Resolution X) (cylinders : bordisms.CylinderSemigroup)
    (h : sectors.IntegralSectorDimensions cylinders)
  (x : X.HSProjector) (y : Y.HSProjector) (V : sectors.SectorDecomposition Y)

include h y in
theorem operator_pairing (f g : X ⟶ Y) :
    ((resolution.decomposition.operator cylinders V f).conjTranspose * resolution.decomposition.operator
      cylinders V g).trace =
      inner ℂ (x.outKet f) (x.outKet g) := by
  rw [← resolution.decomposition.operator_dagger cylinders V, ← resolution.decomposition.operator_comp
    cylinders V resolution.decomposition,
    ← resolution.trace_operator cylinders h _ x.ket x.eq]
  change inner ℂ x.ket (x.outKet (g ≫ imageDagger partitionFunction traceFolds f)) = _
  rw [x.outKet_comp cylinders y, x.outKet_dagger cylinders y, ← compose_adjoint,
    ContinuousLinearMap.adjoint_inner_right, x.outKet_compose_ket cylinders]

include h in
theorem operator_bilinear (a : Y ⟶ X) (b : X ⟶ Y) :
    (V.operator cylinders resolution.decomposition a * resolution.decomposition.operator cylinders V b).trace =
      inner ℂ (bordisms.dagger partitionFunction (y.outKet a)) (x.outKet b) := by
  have he := resolution.operator_pairing cylinders h x y V (imageDagger partitionFunction traceFolds a) b
  rw [V.operator_dagger cylinders resolution.decomposition, Matrix.conjTranspose_conjTranspose,
    y.outKet_dagger cylinders x] at he
  exact he

end Wormholes.TracePairingData.SectorRepresentatives.Resolution
