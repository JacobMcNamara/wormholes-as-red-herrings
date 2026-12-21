module

public import Wormholes.GeometricAction

/-!
# Detecting a change of boundary identification by a closed trace

For s > 0 the kets of C_A(s) and f ∘ C_A(s) agree precisely when
ζ(tr_Bord C_A(2s)) and ζ(tr_Bord (f ∘ C_A(2s))) have the same real
part. The squared distance of the kets is twice the difference
of these real parts.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.BoundaryAction

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (L : boundaryOps.BoundaryAction) (partitionFunction : PartitionFunction reflection) {A : Obj}

include L

theorem post_cylinder_norm_sq (u : boundaryOps.Iso A A) {s : ℝ} (hs : 0 < s) :
    ‖bordisms.ket partitionFunction (boundaryOps.post u (cylinders.cyl A s)) - bordisms.ket partitionFunction
      (cylinders.cyl A s)‖ ^ 2 =
      2 * ((partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A (s + s)))).re -
        (partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post u (cylinders.cyl A (s + s))))).re) := by
  have hm : bordisms.tracePairing (cylinders.cyl A s) (boundaryOps.post u (cylinders.cyl A s)) =
      bordisms.bordismTrace (boundaryOps.post u (cylinders.cyl A (s + s))) := by
    rw [tracePairing, cylinders.self A s hs, bordisms.cyclic, L.post_comp, cylinders.add A s s hs hs]
  have hd : bordisms.tracePairing (cylinders.cyl A s) (cylinders.cyl A s) = bordisms.bordismTrace
    (cylinders.cyl A (s + s)) := by
    rw [tracePairing, cylinders.self A s hs, cylinders.add A s s hs hs]
  rw [norm_sub_rev, ket, ket, PositiveKernel.norm_ket_sub_sq]
  simp only [bordisms.homKernel_value, L.tracePairing_post, hm, hd]
  ring

theorem post_cylinder_ket_iff (u : boundaryOps.Iso A A) {s : ℝ} (hs : 0 < s) :
    bordisms.ket partitionFunction (boundaryOps.post u (cylinders.cyl A s)) = bordisms.ket partitionFunction
      (cylinders.cyl A s) ↔
      (partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post u (cylinders.cyl A (s + s))))).re =
        (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A (s + s)))).re := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, L.post_cylinder_norm_sq partitionFunction u hs,
    mul_eq_zero, or_iff_right (two_ne_zero : (2 : ℝ) ≠ 0), sub_eq_zero, eq_comm]

end Wormholes.TracePairingData.BoundaryOps.BoundaryAction
