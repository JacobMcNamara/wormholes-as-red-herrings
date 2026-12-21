module

public import Wormholes.BUCylinderTraceTest
public import Wormholes.BUOneCylinder

/-!
# The trace of C_A(β) after a change of outgoing boundary identification

For β > 0 the real part of ζ(tr_Bord(v ∘ C_A(β))) is bounded above
by the real part of ζ(tr_Bord C_A(β)). The difference is half the
squared norm of the difference of the corresponding manifold states
at β/2. We also give conditions under which equality at one β implies
equality of the complex amplitudes for all β > 0.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

open Filter
open scoped Topology

open TracePairingData TracePairingData.CBU

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (partitionFunction : PartitionFunction reflection) (L : boundaryOps.BoundaryAction) {A : Obj}
    (v : boundaryOps.Iso A A)
  (s : ℝ) (hs : 0 < s)

include L hs

theorem cylinder_amplitude_gap :
    (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s))).re -
      (partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post v (cylinders.cyl A s)))).re =
      ‖bordisms.ket partitionFunction (boundaryOps.post v (cylinders.cyl A (s/2))) - bordisms.ket
        partitionFunction (cylinders.cyl A (s/2))‖ ^ 2 / 2 := by
  rw [L.post_cylinder_norm_sq partitionFunction v (half_pos hs), add_halves]
  ring

theorem cylinder_amplitude_le :
    (partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post v (cylinders.cyl A s)))).re ≤
      (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s))).re := by
  rw [← sub_nonneg, cylinder_amplitude_gap partitionFunction L v s hs]
  positivity

theorem cylinder_amplitude_eq_of_ket
    (h : bordisms.ket partitionFunction (boundaryOps.post v (cylinders.cyl A (s/2))) =
      bordisms.ket partitionFunction (cylinders.cyl A (s/2))) :
    partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post v (cylinders.cyl A s))) =
      partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s)) := by
  let c := cylinders.cyl A (s/2)
  have he := congrArg (fun x => inner ℂ (bordisms.ket partitionFunction c) x) h
  have hp := half_pos hs
  change inner ℂ (bordisms.ket partitionFunction c) (bordisms.ket partitionFunction (boundaryOps.post v c)) =
    inner ℂ (bordisms.ket partitionFunction c) (bordisms.ket partitionFunction c) at he
  rw [bordisms.overlap, bordisms.overlap, tracePairing, tracePairing, bordisms.cyclic (boundaryOps.post v c),
    L.post_comp] at he
  unfold c at he
  rw [cylinders.self A _ hp, ← cylinders.add A _ _ hp hp, add_halves] at he
  exact he

variable (symmetricLaws : boundaryOps.SymmetricLaws) (traceFolds : bordisms.TraceFolds)

include symmetricLaws traceFolds

theorem post_cylinder_iff_amplitude :
    (∀ t, 0 < t → bordisms.ket partitionFunction (boundaryOps.post v (cylinders.cyl A t)) =
      bordisms.ket partitionFunction (cylinders.cyl A t)) ↔
    (partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post v (cylinders.cyl A s)))).re =
      (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s))).re := by
  rw [← post_one_cylinder_iff symmetricLaws partitionFunction traceFolds v (s/2) (half_pos hs),
    L.post_cylinder_ket_iff partitionFunction v (half_pos hs), add_halves]

theorem cylinder_amplitude_eq_iff_all :
    (partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post v (cylinders.cyl A s)))).re =
      (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s))).re ↔
    ∀ t, 0 < t → partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post v (cylinders.cyl A t))) =
      partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A t)) := by
  refine ⟨fun h t ht => ?_, fun h => congrArg Complex.re (h s hs)⟩
  exact cylinder_amplitude_eq_of_ket partitionFunction L v t ht
    ((post_cylinder_iff_amplitude partitionFunction L v s hs symmetricLaws traceFolds).mpr h _ (half_pos ht))

end Wormholes.TracePairingData
