module

public import Wormholes.FiberAction
public import Wormholes.LpStrong
public import Wormholes.LiftApprox

/-!
# Non-degeneracy (4.8) of the QFT constructed in Theorem 1.1(a)

On each summand of the extended Hilbert space (9.10), convergence
of Ĉ_B(β)x to x follows from the corresponding assertion for the
regular representation. A uniform operator bound near β = 0
extends convergence from finite sums to every vector.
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

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

open BoundaryOps.SymmetricLaws

namespace SectorRepresentatives
variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
  bordisms.CylinderSemigroup)
  {A B C : Obj} {i j : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}

open Filter
open scoped Topology

theorem fiberOp_cylinder_bound (A : Obj) :
    ∃ M : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, ‖sectors.fiberOp cylinders (cylinders.cyl A t)‖ ≤ M := by
  obtain ⟨M,hm,hb⟩ :=
    regularL_collar_eventually_uniform_bound partitionFunction traceFolds cylinders (inBicommutant_id
      partitionFunction traceFolds A)
  refine ⟨M, hb.mono fun t ht => ?_⟩
  exact sectors.fiberMap_norm_le cylinders _ (regularL_inBicommutant partitionFunction traceFolds
    (bordisms.ket partitionFunction (cylinders.cyl A t))) hm ht

theorem hsSector_cylinder_strong (i : sectors.Index) (A : Obj) (x : sectors.HSFromSector cylinders i A) :
    Tendsto (fun t => sectors.hsSectorMap cylinders i _ (regularL_inBicommutant partitionFunction traceFolds
      (bordisms.ket partitionFunction (cylinders.cyl A t))) x)
      (𝓝[>] 0) (𝓝 x) :=
  tendsto_subtype_rng.mpr (left_cylinder_strong partitionFunction traceFolds cylinders (sectors.rep i).obj
    A x.val)

/-- The limit in (4.8) for x in the full Hilbert direct sum (9.10). -/
theorem fiberOp_strong (A : Obj) (x : sectors.extendedHilbert cylinders A) :
    Tendsto (fun t => sectors.fiberOp cylinders (cylinders.cyl A t) x) (𝓝[>] 0) (𝓝 x) := by
  refine lp_strong_of_uniform (E := fun d : sectors.SectorFiberIndex cylinders =>
    sectors.HSFromSector cylinders d.1 A)
    (𝓝[>] 0) (fun t => sectors.fiberOp cylinders (cylinders.cyl A t))
      (sectors.fiberOp_cylinder_bound cylinders A) ?_ x
  intro d y
  simp only [fiberOp, fiberMap_single]
  have h := lp.isometry_single (p := 2) (E := fun d : sectors.SectorFiberIndex cylinders =>
    sectors.HSFromSector cylinders d.1 A) d
  exact (h.continuous.tendsto y).comp (sectors.hsSector_cylinder_strong cylinders d.1 A y)

end SectorRepresentatives
end Wormholes.TracePairingData
