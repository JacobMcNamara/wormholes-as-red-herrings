module

public import Wormholes.KoszulBraiding
public import Wormholes.FunctorialQFT

/-!
# Symmetric monoidality on completed Hilbert tensors

The comparison uses the geometric exchange of the two outgoing
boundaries. Neither the labeling twist nor a pivotal comparison enters
the target braiding.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.FunctorialQFT

universe h i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {boundaryOps : BoundaryOps.{i} kets} (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)

open HilbertTensor

/-- Equality of the two composites of unitaries in the braiding square. -/
theorem koszul_square (A B : Obj) :
    (𝒵.tensor A B).trans (𝒵.map (boundaryOps.swap A B)) =
      (koszul (𝒵.grade A) (𝒵.grade B)).trans (𝒵.tensor B A) := by
  apply unitary_ext_on_homogeneous (𝒵.grade A) (𝒵.grade B)
  intro p r x y hx hy
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    𝒵.swap A B p r x y hx hy,koszul_homogeneous _ _ hx hy,map_smul]

theorem koszul_symmetry (A B : Obj) (t : HilbertTensor (𝒵.evolution.stateSpace A) (𝒵.evolution.stateSpace B)) :
    𝒵.map (boundaryOps.swap A B) (𝒵.tensor A B t) =
      𝒵.tensor B A (koszul (𝒵.grade A) (𝒵.grade B) t) :=
  DFunLike.congr_fun (𝒵.koszul_square A B) t

end Wormholes.TracePairingData.FunctorialQFT
