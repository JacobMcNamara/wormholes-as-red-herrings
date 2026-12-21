module

public import Wormholes.TFDTheory
public import Wormholes.TFDDetermination

/-!
# The expansion (5.13) at any one β > 0 determines 𝒯̂_B

With a common energy eigenbasis |n⟩, the coefficient of |n⟩
in the first tensor factor is exp(−β Eₙ/2) 𝒯̂_B |n⟩. Since the
exponential is nonzero, (5.13) fixes 𝒯̂_B on a Hilbert basis and
hence on ℋ̃_B.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.FunctorialQFT

open Filter
open scoped Topology

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps kets}
  (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction) (L : boundaryOps.GluingIdentities) (twistLaws :
    boundaryOps.TwistLaws) (A : Obj)

theorem tfd_at :
    ∃ (I : Set (𝒵.evolution.stateSpace A)) (e : HilbertBasis I ℂ (𝒵.evolution.stateSpace A)) (energy : I → ℝ),
      (∀ i r, 0 < r → 𝒵.evolution.op (cylinders.cyl A r) (e i) = (Real.exp (-r * energy i) : ℂ) • e i) ∧
      ∀ β : ℝ, 0 < β → ∀ J : 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (kets.bar A),
        HasSum (fun i => (Real.exp (-(β / 2) * energy i) : ℂ) •
          𝒵.pure A (kets.bar A) (e i) (J (e i)))
          (𝒵.evolution.op (kets.ketBordism A A (cylinders.cyl A (β / 2))) 𝒵.evolution.one) ↔ J =
            𝒵.𝒯 L twistLaws A := by
  obtain ⟨I,e,energy,he,_⟩ := 𝒵.tfd_energy_basis L twistLaws A
  refine ⟨I,e,energy,he,?_⟩
  intro β hβ J
  have hs := half_pos hβ
  exact (HilbertPair.ofUnitary (𝒵.tensor A (kets.bar A))).tfd_diagonal_iff
    (𝒵.𝒯 L twistLaws A) J (𝒵.evolution.op (cylinders.cyl A (β / 2))) e
    (𝒵.evolution.op (kets.ketBordism A A (cylinders.cyl A (β / 2))) 𝒵.evolution.one)
    (𝒵.evolution.cylinder_injective A _ hs) (𝒵.tfd_coefficient L twistLaws A _ hs)
    (fun i => (Real.exp (-(β / 2) * energy i) : ℂ)) (fun i => he i _ hs)

end Wormholes.TracePairingData.FunctorialQFT
