module

public import Wormholes.ReconstructionStatements
public import Wormholes.SectorTests
public import Wormholes.FiniteDecomposition
public import Wormholes.ProjectorProduct

/-!
# Vectors fixed by Hilbert–Schmidt projectors

In the proof of Theorem 1.1(c) we first work with x ∈ ℋ̃_A fixed by a
projector in 𝒞_BU^HS(A → A). Here we view the projector in 𝒞_BU^vN
by left multiplication and let it act on ℋ̃_A. Every minimal projector
is Hilbert–Schmidt. Such vectors include 1 ∈ ℋ̃_∅ ≃ ℂ and are closed
under tensor products and fermion parity.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace Realization

variable {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction)

/-- There is a projector p in the image of 𝒞_BU^HS(A → A) whose
action on ℋ̃_A fixes x. -/
def FixedByHSProjector (A : Obj) (x : 𝒵.evolution.stateSpace A) : Prop :=
  ∃ leftFamily : bordisms.LeftFamily partitionFunction A A, ∃ hp : IsProjector partitionFunction
    identities.traceFolds leftFamily,
    (∃ a : bordisms.HSHom partitionFunction A A, regularL partitionFunction identities.traceFolds a =
      leftFamily) ∧ 𝒵.extended hp.mem x = x

/-- Every minimal projector is a Hilbert–Schmidt morphism. -/
theorem fixedByHSProjector_of_fixedByMinimalProjector (A : Obj) (x : 𝒵.evolution.stateSpace A)
    (hx : 𝒵.FixedByMinimalProjector A x) :
    𝒵.FixedByHSProjector A x := by
  obtain ⟨p, hp, hfix⟩ := hx
  exact ⟨p, hp.1, minimal_is_hilbertSchmidt partitionFunction identities.traceFolds cylinders hp, hfix⟩

/-- The tensor product of the two projectors fixes x ⊗ y. -/
theorem fixedByHSProjector_pure (A B : Obj) (x : 𝒵.evolution.stateSpace A) (y : 𝒵.evolution.stateSpace B)
    (hx : 𝒵.FixedByHSProjector A x) (hy : 𝒵.FixedByHSProjector B y) :
    𝒵.FixedByHSProjector (disjointUnion.obj A B) (𝒵.gradedTensor.pure A B x y) := by
  obtain ⟨p, hp, ⟨a, ha⟩, hpx⟩ := hx
  obtain ⟨q, hq, ⟨b, hb⟩, hqy⟩ := hy
  refine ⟨identities.partialComposition.product partitionFunction p q,
    identities.partialComposition.product_isProjector partitionFunction identities.traceFolds cylinders
      identities.gluing hp hq,
    ⟨disjointUnion.tensor partitionFunction A A B B a b, identities.partialComposition.product_represented
      partitionFunction identities.traceFolds identities.gluing a b ha hb⟩,
    ?_⟩
  rw [𝒵.tensor hp.mem hq.mem, hpx, hqy]

/-- The same projector fixes (−1)^F x. -/
theorem fixedByHSProjector_parity (A : Obj) (x : 𝒵.evolution.stateSpace A) (hx : 𝒵.FixedByHSProjector A x) :
    𝒵.FixedByHSProjector A ((𝒵.gradedTensor.grade A).parity x) := by
  obtain ⟨p, hp, ha, hpx⟩ := hx
  refine ⟨p, hp, ha, ?_⟩
  have hc := 𝒵.evolution.symmetry_intertwines_lift 𝒵.gradedTensor.constraints identities.traceFolds
    𝒵.presentation
    hp.mem 𝒵.gradedTensor.paritySymmetry
  have H := DFunLike.congr_fun hc x
  change (𝒵.gradedTensor.grade A).parity (𝒵.extended hp.mem x) =
    𝒵.extended hp.mem ((𝒵.gradedTensor.grade A).parity x) at H
  rw [hpx] at H
  exact H.symm

/-- The identity of ∅, represented by the empty bordism, fixes 1 ∈ ℋ̃_∅. -/
theorem fixedByHSProjector_one : 𝒵.FixedByHSProjector spatial.empty 𝒵.evolution.one := by
  let leftFamily : bordisms.LeftFamily partitionFunction spatial.empty spatial.empty :=
    fun A => ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction A spatial.empty)
  have hp : IsProjector partitionFunction identities.traceFolds leftFamily := by
    refine ⟨inBicommutant_id partitionFunction identities.traceFolds spatial.empty, fun _ _ => rfl, ?_⟩
    intro A
    exact ContinuousLinearMap.adjoint_id
  have ha : regularL partitionFunction identities.traceFolds (spatial.emptyKet partitionFunction) =
    leftFamily := by
    funext A
    apply ContinuousLinearMap.ext
    intro x
    exact spatial.unit_left partitionFunction identities.traceFolds x
  refine ⟨leftFamily, hp, ⟨spatial.emptyKet partitionFunction, ha⟩, ?_⟩
  change EuclideanEvolution.lift 𝒵.presentation (inBicommutant_id partitionFunction identities.traceFolds
    spatial.empty) 𝒵.evolution.one = 𝒵.evolution.one
  rw [EuclideanEvolution.lift_id, ContinuousLinearMap.id_apply]

end Realization
end Wormholes.TracePairingData
