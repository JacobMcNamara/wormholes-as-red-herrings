module

public import Wormholes.BUAtomic
public import Wormholes.BUSectorHilbert

/-!
# Finiteness from a vanishing bound on sector projections

Each occurrence contributes an orthogonal projection of norm one.
A cofinite bound tending to zero therefore forces the resolution
to have only finitely many occurrences.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X : CBU.{w} bordisms partitionFunction traceFolds}

/-- The range projections of a resolution form a weak-star null family. -/
theorem SectorResolution.tendsto_range (d : SectorResolution X) :
    Tendsto (fun i : d.occurrences => weak i.val.range) cofinite (𝓝 (weak (0 : X ⟶ X))) := by
  have he : weak (0 : X ⟶ X) = 0 := map_zero (weakLinear X X)
  rw [he]
  exact d.normal.summable.tendsto_cofinite_zero

/-- Each occurrence is the isometric image of a nonzero sector. -/
theorem SectorIn.range_norm (cylinders : bordisms.CylinderSemigroup) (v : SectorIn X) : ‖v.range‖ = 1 := by
  have hi := cstar_identity (dagger v.inclusion)
  rw [dagger_dagger, dagger_norm, ← cstar_identity, v.isometry] at hi
  exact hi.trans (sector_of_minimal.{w} cylinders v.obj v.minimal).id_norm

/-- A null upper bound on the norms of the range projections forces finiteness. -/
theorem finite_of_sector_bound (cylinders : bordisms.CylinderSemigroup) (d : SectorResolution X)
    {r : d.occurrences → ℝ} (hr : Tendsto r cofinite (𝓝 0))
    (h : ∀ i : d.occurrences, ‖i.val.range‖ ≤ r i) : Finite d.occurrences := by
  by_contra hn
  have : Infinite d.occurrences := ⟨hn⟩
  obtain ⟨i, hi⟩ := (hr.eventually_lt_const zero_lt_one).exists
  exact hi.not_ge ((i.val.range_norm cylinders).symm.le.trans (h i))

end Wormholes.TracePairingData.CBU
