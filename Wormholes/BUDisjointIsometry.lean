module

public import Wormholes.BUKetCompositeThroughEmpty
public import Wormholes.DisjointUnion
public import Wormholes.HilbertPair

/-!
# Disjoint preparations as an isometric inclusion

A boundary identification out of the empty boundary gives a source
relabeling preserving the closed Gram pairing. This removes the unitor
from the overlap of paired preparations. Multiplicativity then gives the
isometry on completed Hilbert tensor products for arbitrary boundaries.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {B C X Y : Obj}

/-- Precomposing with the relabeled empty bordism preserves the Gram pairing. -/
theorem tracePairing_comp_post_empty (gluing : boundaryOps.Gluing) (ketBoundaryIsos :
    boundaryOps.KetBoundaryIsos)
    (u : boundaryOps.Iso spatial.empty X) (x y : bordisms.Hom X Y) :
    bordisms.tracePairing (bordisms.comp x (boundaryOps.post u (spatial.closed.symm 1)))
      (bordisms.comp y (boundaryOps.post u (spatial.closed.symm 1))) =
      bordisms.tracePairing x y := by
  have h (a : bordisms.Hom X Y) (b : bordisms.Hom Y spatial.empty) (hb : boundaryOps.post u b = bordisms.dag a)
      (f : bordisms.Hom spatial.empty Y) :
      bordisms.tracePairing (bordisms.comp a (boundaryOps.post u (spatial.closed.symm 1))) f =
        bordisms.tracePairing (bordisms.dag b) f := by
    rw [bordisms.tracePairing_left, ← hb, gluing.post_comp,
      ketBoundaryIsos.tracePairing_post, ← spatial.unit_out (bordisms.dag b), bordisms.tracePairing_left,
      bordisms.invol]
  obtain ⟨x', hx⟩ := (ketBoundaryIsos.post_equiv u).surjective (bordisms.dag x)
  obtain ⟨y', hy⟩ := (ketBoundaryIsos.post_equiv u).surjective (bordisms.dag y)
  rw [h x x' hx, ← bordisms.tracePairing_star, h y y' hy, bordisms.tracePairing_star, bordisms.tracePairing_dag,
    ← ketBoundaryIsos.tracePairing_post u x' y', hx, hy, bordisms.tracePairing_dag, bordisms.tracePairing_star,
      bordisms.tracePairing_star]

theorem pairPreparation_gram (gluing : boundaryOps.Gluing) (ketBoundaryIsos : boundaryOps.KetBoundaryIsos)
    (g : bordisms.Hom spatial.empty B) (z : bordisms.Hom spatial.empty C)
    (g' : bordisms.Hom spatial.empty B) (z' : bordisms.Hom spatial.empty C) :
    bordisms.tracePairing (pairPreparation boundaryOps g z) (pairPreparation boundaryOps g' z') =
      bordisms.tracePairing g g' * bordisms.tracePairing z z' := by
  rw [pairPreparation, pairPreparation, tracePairing_comp_post_empty gluing ketBoundaryIsos,
    disjointUnion.tracePairing_pair]

/-- Disjoint union of fillings via the preparation equivalences. -/
def disjointFilling (boundaryOps : BoundaryOps kets) (M : reflection.Filling B) (N : reflection.Filling C) :
    reflection.Filling (disjointUnion.obj B C) :=
  spatial.prepare _ (pairPreparation boundaryOps ((spatial.prepare B).symm M) ((spatial.prepare C).symm N))

theorem disjointFilling_overlap (gluing : boundaryOps.Gluing) (ketBoundaryIsos : boundaryOps.KetBoundaryIsos)
    (M : reflection.Filling B) (N : reflection.Filling C) (M' : reflection.Filling B)
      (N' : reflection.Filling C) :
    reflection.overlap (disjointFilling boundaryOps M N) (disjointFilling boundaryOps M' N') =
      reflection.overlap M M' * reflection.overlap N N' := by
  rw [disjointFilling, disjointFilling, spatial.pairing, pairPreparation_gram gluing ketBoundaryIsos,
    ← spatial.pairing, ← spatial.pairing]
  simp only [Equiv.apply_symm_apply]

theorem disjointFilling_kernel (gluing : boundaryOps.Gluing) (ketBoundaryIsos : boundaryOps.KetBoundaryIsos)
    (partitionFunction : PartitionFunction reflection)
    (M : reflection.Filling B) (N : reflection.Filling C) (M' : reflection.Filling B)
      (N' : reflection.Filling C) :
    (partitionFunction.kernel (disjointUnion.obj B C)).value (disjointFilling boundaryOps M N)
      (disjointFilling boundaryOps M' N') =
      (partitionFunction.kernel B).value M M' * (partitionFunction.kernel C).value N N' := by
  rw [partitionFunction.kernel_value, disjointFilling_overlap gluing ketBoundaryIsos, map_mul,
    partitionFunction.kernel_value, partitionFunction.kernel_value]

/-- The inclusion of states prepared by disjoint union. -/
def disjointIsometry (gluing : boundaryOps.Gluing) (ketBoundaryIsos : boundaryOps.KetBoundaryIsos)
    (partitionFunction : PartitionFunction reflection) (B C : Obj) :
    HilbertTensor (partitionFunction.kernel B).Hilbert (partitionFunction.kernel C).Hilbert →ₗᵢ[ℂ]
      (partitionFunction.kernel (disjointUnion.obj B C)).Hilbert :=
  disjointUnionIsometry (partitionFunction.kernel B) (partitionFunction.kernel C) (partitionFunction.kernel
    (disjointUnion.obj B C))
    (disjointFilling boundaryOps) (disjointFilling_kernel gluing ketBoundaryIsos partitionFunction)

theorem disjointIsometry_ket (gluing : boundaryOps.Gluing) (ketBoundaryIsos : boundaryOps.KetBoundaryIsos)
    (partitionFunction : PartitionFunction reflection)
    (M : reflection.Filling B) (N : reflection.Filling C) :
    disjointIsometry gluing ketBoundaryIsos partitionFunction B C (HilbertTensor.pure
      ((partitionFunction.kernel B).ket M) ((partitionFunction.kernel C).ket N)) =
      (partitionFunction.kernel (disjointUnion.obj B C)).ket (disjointFilling boundaryOps M N) :=
  disjointUnionIsometry_tensorKet (partitionFunction.kernel B) (partitionFunction.kernel C)
    (partitionFunction.kernel (disjointUnion.obj B C))
    (disjointFilling boundaryOps) (disjointFilling_kernel gluing ketBoundaryIsos partitionFunction) M N

end Wormholes.TracePairingData.BoundaryOps
