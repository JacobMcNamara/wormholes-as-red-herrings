module

public import Wormholes.TFDExpansion
public import Wormholes.TFDCylinderBasis
public import Wormholes.QFTComparison

/-!
# The thermofield double state of a functorial QFT

The ket bordisms of the cylinders determine the antiunitary 𝒯̂_B.
A common energy eigenbasis diagonalizes the operators Ĉ_B(t) for
all t > 0. Using the same basis at every β > 0 gives the expansion
(5.13) of |TFD_β⟩ = |C_B(β/2)⟩.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.FunctorialQFT

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps kets}
  (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction) (L : boundaryOps.GluingIdentities) (twistLaws :
    boundaryOps.TwistLaws) (A : Obj)

theorem tfd_coefficient (s : ℝ) (hs : 0 < s) (x y : 𝒵.evolution.stateSpace A) :
    inner ℂ (𝒵.pure A (kets.bar A) y (𝒵.𝒯 L twistLaws A x))
      (𝒵.evolution.op (kets.ketBordism A A (cylinders.cyl A s)) 𝒵.evolution.one) =
    inner ℂ y (𝒵.evolution.op (cylinders.cyl A s) x) :=
  kets.antiunitary_coefficient 𝒵.evolution 𝒵.gradedFactorization.toFactorization
    ((𝒵.toQFTWithBilinearTensorMap.toQFTWithSpinStatistics L.isomorphismsOnCylinders twistLaws).realization
      L.isomorphismsOnCylinders).snake
    A s hs x y

theorem tfd_unique (J : 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (kets.bar A))
    (hJ : ∀ s > 0, ∀ x y, inner ℂ (𝒵.pure A (kets.bar A) y (J x))
      (𝒵.evolution.op (kets.ketBordism A A (cylinders.cyl A s)) 𝒵.evolution.one) = inner ℂ y (𝒵.evolution.op
        (cylinders.cyl A s) x)) :
    J = 𝒵.𝒯 L twistLaws A :=
  HilbertPair.tfd_unique (HilbertPair.ofUnitary (𝒵.tensor A (kets.bar A))) J (𝒵.𝒯 L twistLaws A)
    (fun s => 𝒵.evolution.op (cylinders.cyl A s))
    (fun s => 𝒵.evolution.op (kets.ketBordism A A (cylinders.cyl A s)) 𝒵.evolution.one)
    (𝒵.evolution.nondegenerate A) hJ (𝒵.tfd_coefficient L twistLaws A)

theorem tfd_energy_basis :
    ∃ (s : Set (𝒵.evolution.stateSpace A)) (e : HilbertBasis s ℂ (𝒵.evolution.stateSpace A)) (energy : s → ℝ),
      (∀ i r, 0 < r → 𝒵.evolution.op (cylinders.cyl A r) (e i) = (Real.exp (-r * energy i) : ℂ) • e i) ∧
      ∀ β > 0, HasSum (fun i => (Real.exp (-(β / 2) * energy i) : ℂ) •
        𝒵.pure A (kets.bar A) (e i) (𝒵.𝒯 L twistLaws A (e i)))
        (𝒵.evolution.op (kets.ketBordism A A (cylinders.cyl A (β / 2))) 𝒵.evolution.one) := by
  obtain ⟨s, e, energy, he⟩ :=
    ((𝒵.toQFTWithBilinearTensorMap.toQFTWithSpinStatistics L.isomorphismsOnCylinders twistLaws).realization
      L.isomorphismsOnCylinders).energy_basis A
  refine ⟨s, e, energy, he, ?_⟩
  intro β hβ
  have hs : 0 < β / 2 := half_pos hβ
  exact HilbertPair.tfd_diagonal (HilbertPair.ofUnitary (𝒵.tensor A (kets.bar A)))
    (𝒵.𝒯 L twistLaws A) (𝒵.evolution.op (cylinders.cyl A (β / 2))) e
    (𝒵.evolution.op (kets.ketBordism A A (cylinders.cyl A (β / 2))) 𝒵.evolution.one)
    (𝒵.tfd_coefficient L twistLaws A _ hs)
    (fun i => (Real.exp (-(β / 2) * energy i) : ℂ)) (fun i => he i _ hs)

end Wormholes.TracePairingData.FunctorialQFT
