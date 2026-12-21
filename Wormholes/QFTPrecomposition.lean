module

public import Wormholes.FunctorialQFT
public import Wormholes.GeometricAction

/-!
# Relabeling the input of a bordism in a unitary theory

The input operation is defined by reflecting the output operation.
Adjointness and unitarity give its action on every state without an
identity bordism or a cylinder limit.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.FunctorialQFT

universe h i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps.{i} kets}
  (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction) {A B C : Obj}

/-- A simultaneous change of the input label and the input state cancels. -/
theorem pre_apply (u : boundaryOps.Iso A B) (f : bordisms.Hom A C) (x : 𝒵.evolution.stateSpace A) :
    𝒵.evolution.op (boundaryOps.pre u f) (𝒵.map u x) = 𝒵.evolution.op f x := by
  apply ext_inner_left ℂ
  intro y
  rw [BoundaryOps.pre, 𝒵.evolution.adjoint, ContinuousLinearMap.adjoint_inner_right, 𝒵.post,
    LinearIsometryEquiv.inner_map_map, 𝒵.evolution.adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- The input operation acts by the inverse unitary. -/
theorem pre_eq (u : boundaryOps.Iso A B) (f : bordisms.Hom A C) (y : 𝒵.evolution.stateSpace B) :
    𝒵.evolution.op (boundaryOps.pre u f) y = 𝒵.evolution.op f ((𝒵.map u).symm y) := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using 𝒵.pre_apply u f ((𝒵.map u).symm y)

/-- A geometric inverse, when given, realizes the inverse unitary. -/
theorem map_inv_apply (L : boundaryOps.BoundaryAction) (u : boundaryOps.Iso A B) (y : 𝒵.evolution.stateSpace B) :
    𝒵.map (L.inv u) y = (𝒵.map u).symm y := by
  apply (𝒵.map u).injective
  rw [← 𝒵.comp, L.comp_inv, 𝒵.ident, LinearIsometryEquiv.apply_symm_apply]

end Wormholes.TracePairingData.FunctorialQFT
