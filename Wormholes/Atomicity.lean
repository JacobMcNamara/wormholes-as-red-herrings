module
public import Wormholes.MinimalProjector
public import Wormholes.MaximalProjectors
public import Wormholes.ProjectorJoin

/-!
# Atomicity of the regular double commutant

Every projection, including one of infinite Hilbert trace, is the join
of an orthogonal family of minimal projections. Every one of these
minimal projections is represented by an actual Hilbert arrow.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C X : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

variable (cylinders : bordisms.CylinderSemigroup)

include cylinders in
theorem atomicity {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (hp : IsProjector partitionFunction traceFolds leftFamily) :
    ∃ s : Set (bordisms.LeftFamily partitionFunction A A), s.Pairwise Orthogonal ∧
      (∀ q ∈ s, MinimalProjector partitionFunction traceFolds q ∧ Under q leftFamily ∧
        ∃ a : bordisms.HSHom partitionFunction A A, regularL partitionFunction traceFolds a = q) ∧
      ∀ r, IsProjector partitionFunction traceFolds r → (∀ q ∈ s, Under q r) → Under leftFamily r := by
  obtain ⟨s, hs, horth, hmax⟩ := exists_maximal_orthogonal partitionFunction traceFolds hp
  obtain ⟨u, hu, hub, hlub⟩ :=
    exists_projector_join partitionFunction traceFolds s (fun q h => (hs q h).1.1)
  have hle := hlub leftFamily hp fun q h => (hs q h).2
  have heq : leftFamily = u := by
    by_contra hn
    obtain ⟨r, hr, hrle⟩ := exists_minimalProjector_le partitionFunction traceFolds cylinders (hp.sub hu hle)
      (sub_ne_zero.mpr hn)
    apply hmax r hr (hrle.trans (hle.sub_under hp))
    intro q hq
    have hf := (hle.orthogonal_sub hp hu).under_left hrle
    intro X x
    rw [← (hub q hq).reverse (hs q hq).1.1 hu, hf, map_zero]
  refine ⟨s, horth, fun q h => ⟨(hs q h).1, (hs q h).2,
    minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders (hs q h).1⟩, ?_⟩
  rw [heq]
  exact hlub

end Wormholes.TracePairingData
