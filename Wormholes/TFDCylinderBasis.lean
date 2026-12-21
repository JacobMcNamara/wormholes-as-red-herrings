module

public import Wormholes.TFDSpectral
public import Wormholes.TFDEnergy
public import Wormholes.TFDCylinderInjective
public import Wormholes.QFTWithCylinderIdentities

/-!
# A common energy basis for all C_A(β), β > 0

Use the invariant finite-dimensional eigenspaces of one compact
injective cylinder operator. The semigroup law (3.22),
self-adjointness and strong convergence at zero give the exponential
law on each joint eigenvector.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}

namespace EuclideanEvolution

variable (evolution : EuclideanEvolution spatial partitionFunction cylinders)

theorem cylinder_energy_basis (A : Obj) (hk : IsCompactOperator (evolution.op (cylinders.cyl A 1))) :
    ∃ (s : Set (evolution.stateSpace A)) (e : HilbertBasis s ℂ (evolution.stateSpace A)) (energy : s → ℝ),
      ∀ i t, 0 < t → evolution.op (cylinders.cyl A t) (e i) = (Real.exp (-t * energy i) : ℂ) • e i := by
  let T : ℝ → evolution.stateSpace A →L[ℂ] evolution.stateSpace A := fun t => evolution.op (cylinders.cyl A t)
  have hs (t : ℝ) (ht : 0 < t) : IsSelfAdjoint (T t) := by
    change (evolution.op (cylinders.cyl A t)).adjoint = evolution.op (cylinders.cyl A t)
    rw [← evolution.adjoint, cylinders.self A t ht]
  have ha (s t : ℝ) (hs : 0 < s) (ht : 0 < t) : T (s + t) = (T s).comp (T t) := by
    unfold T
    rw [cylinders.add A s t hs ht, evolution.comp]
  have hc (s t : Set.Ioi (0 : ℝ)) : Commute (T s) (T t) := by
    change (T s).comp (T t) = (T t).comp (T s)
    rw [← ha _ _ s.property t.property, ← ha _ _ t.property s.property, add_comm]
  obtain ⟨s, e, μ, hd⟩ := exists_joint_hilbertBasis (fun t : Set.Ioi (0 : ℝ) => T t)
    (fun t => hs t t.property) hc ⟨1, one_pos⟩ hk (evolution.cylinder_injective A 1 one_pos)
  have henergy (i : s) := exists_energy_of_joint_eigenvector T (e i)
    (e.orthonormal.ne_zero i) hs ha (evolution.nondegenerate A (e i))
    (fun t ht => ⟨μ i ⟨t, ht⟩, hd i ⟨t, ht⟩⟩)
  choose energy h using henergy
  exact ⟨s, e, energy, h⟩

end EuclideanEvolution

variable {disjointUnion : bordisms.TensorData} {kets : KetBordisms spatial disjointUnion cylinders}
  {cylinderIsos : CylindersWithIsomorphisms kets}

theorem QFTWithCylinderIdentities.energy_basis (𝒵 : QFTWithCylinderIdentities cylinderIsos partitionFunction)
    (A : Obj) :
    ∃ (s : Set (𝒵.evolution.stateSpace A)) (e : HilbertBasis s ℂ (𝒵.evolution.stateSpace A)) (energy : s → ℝ),
      ∀ i t, 0 < t → 𝒵.evolution.op (cylinders.cyl A t) (e i) = (Real.exp (-t * energy i) : ℂ) • e i :=
  𝒵.evolution.cylinder_energy_basis A (𝒵.compact_op _)

end Wormholes.TracePairingData
