module
public import Wormholes.TensoratorCoefficients
public import Wormholes.HartleHawkingSector
public import Wormholes.RepresentativeTensor

/-!
# A finite solvability criterion for (9.12)

Fix the unit component and impose a closed condition C on one further
unitary gₐ. Each test against f : ρ → A ⊔ B involves just g_μ, g_ν
and g_ρ. Compactness gives a simultaneous solution with condition C
if every finite system has one.

For C trivial this gives a criterion for unitary monoidal isomorphism.
For a single theory, taking C to be a lower bound on ‖gₐ x − x‖
gives a criterion for the existence of a symmetry moving x by at least
that amount. The proofs of Theorem 1.1(b) and (c) use characters
and spectra respectively (`SliceReconstruction`, `InvariantStates`).
-/
@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData
universe h h'
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace AnalyticData
variable (identities : AnalyticData kets) (sectors : SectorRepresentatives bordisms partitionFunction
  identities.traceFolds)

/-- The tensor unit, the distinguished sector a and the sectors in the tests. -/
def indices (a : sectors.Index) (s : Finset (identities.TensoratorTest sectors)) : Finset sectors.Index := by
  classical
  exact insert (sectors.unitIndex spatial) (insert a (s.image TensoratorTest.μ ∪ s.image TensoratorTest.ν ∪
    s.image TensoratorTest.ρ))

end AnalyticData

namespace Realization

open EuclideanEvolution
variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
  (𝒵₂ : Realization.{h'} identities partitionFunction)
  (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)

theorem tensor_iff_intertwinesTensoratorAt (u : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution) :
    (∀ A B x y, u.app (disjointUnion.obj A B) (𝒵₁.gradedTensor.pure A B x y) =
      𝒵₂.gradedTensor.pure A B (u.app A x) (u.app B y)) ↔
    ∀ c : identities.TensoratorTest sectors, 𝒵₁.intertwinesTensoratorAt 𝒵₂ sectors (𝒵₁.sectorUnitariesOf 𝒵₂
      sectors u) c :=
  ⟨𝒵₁.intertwinesTensoratorAt_of_tensor 𝒵₂ sectors u, fun h =>
    𝒵₁.tensor_of_representatives 𝒵₂ sectors u (𝒵₁.tensor_sectors_of_coefficients 𝒵₂ sectors u h)⟩

variable (v : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution) (a : sectors.Index)
  (C : (𝒵₁.sectorFiber sectors a ≃ₗᵢ[ℂ] 𝒵₂.sectorFiber sectors a) → Prop)

/-- Fix the unit map, require C on gₐ, and impose the indicated coefficients
of (9.12). Each uses two input sectors and one output sector, possibly repeated. -/
def componentEquations (s : Finset (identities.TensoratorTest sectors)) (g : 𝒵₁.SectorUnitaries 𝒵₂ sectors) :
    Prop :=
  g (sectors.unitIndex spatial) = 𝒵₁.sectorUnitariesOf 𝒵₂ sectors v (sectors.unitIndex spatial) ∧ C (g a) ∧
    ∀ c ∈ s, 𝒵₁.intertwinesTensoratorAt 𝒵₂ sectors g c

theorem restrict_components (s : Finset (identities.TensoratorTest sectors)) (g : 𝒵₁.SectorUnitaries 𝒵₂ sectors)
    (h : 𝒵₁.componentEquations 𝒵₂ sectors v a C s g) :
    𝒵₁.componentEquations 𝒵₂ sectors v a C s
      (𝒵₁.extendSectorUnitaries 𝒵₂ sectors (identities.indices sectors a s) (fun i => g i.val)) := by
  classical
  let g' := 𝒵₁.extendSectorUnitaries 𝒵₂ sectors (identities.indices sectors a s) (fun i => g i.val)
  have e (i) (hi : i ∈ identities.indices sectors a s) : g' i = g i :=
    𝒵₁.extendSectorUnitaries_apply 𝒵₂ sectors _ (fun j => g j.val) i hi
  refine ⟨(e _ (by simp [AnalyticData.indices])).trans h.1, ?_, ?_⟩
  · change C (g' a)
    rw [e _ (by simp [AnalyticData.indices])]
    exact h.2.1
  · intro c hc x y z
    change _ = 𝒵₂.tensoratorCoefficient sectors c (g' c.μ x) (g' c.ν y) (g' c.ρ z)
    have hi : c.μ ∈ identities.indices sectors a s := by
      unfold AnalyticData.indices
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))))
    have hj : c.ν ∈ identities.indices sectors a s := by
      unfold AnalyticData.indices
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))))
    have hk : c.ρ ∈ identities.indices sectors a s := by
      unfold AnalyticData.indices
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)))
    rw [e c.μ hi, e c.ν hj, e c.ρ hk]
    exact h.2.2 c hc x y z

/-- Every finite subsystem is solvable with the prescribed unit component and condition C. -/
def FiniteComponentEquations : Prop :=
  ∀ s : Finset (identities.TensoratorTest sectors), ∃ g : 𝒵₁.FiniteSectorUnitaries 𝒵₂ sectors
    (identities.indices sectors a s),
    𝒵₁.componentEquations 𝒵₂ sectors v a C s (𝒵₁.extendSectorUnitaries 𝒵₂ sectors _ g)

theorem finiteComponentEquations_iff
    (hc : IsClosed {k | C (𝒵₁.sectorUnitariesOf 𝒵₂ sectors (v.translate k) a)}) :
    𝒵₁.FiniteComponentEquations 𝒵₂ sectors v a C ↔
      ∃ u : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution, C (𝒵₁.sectorUnitariesOf 𝒵₂ sectors u a) ∧
        ∀ A B x y, u.app (disjointUnion.obj A B) (𝒵₁.gradedTensor.pure A B x y) =
          𝒵₂.gradedTensor.pure A B (u.app A x) (u.app B y) := by
  let _ : CompactSpace (𝒵₁.evolution.SymmetryGroup 𝒵₁.evolution.bordismConstraints) :=
    𝒵₁.evolution.symmetryGroup_compactSpace 𝒵₁.evolution.bordismConstraints 𝒵₁.presentation
  constructor
  · intro h
    have hf := compact_constraints (fun k => C (𝒵₁.sectorUnitariesOf 𝒵₂ sectors (v.translate k) a)) hc
      (fun c k => 𝒵₁.intertwinesTensoratorAt 𝒵₂ sectors (𝒵₁.sectorUnitariesOf 𝒵₂ sectors (v.translate k)) c)
      (𝒵₁.closed_tensoratorCoefficient 𝒵₂ sectors v)
    suffices ∀ s : Finset (identities.TensoratorTest sectors), ∃ k, C (𝒵₁.sectorUnitariesOf 𝒵₂ sectors
      (v.translate k) a) ∧
        ∀ c ∈ s, 𝒵₁.intertwinesTensoratorAt 𝒵₂ sectors (𝒵₁.sectorUnitariesOf 𝒵₂ sectors (v.translate k)) c by
      obtain ⟨k, hk, hs⟩ := hf.mpr this
      exact ⟨v.translate k, hk, (𝒵₁.tensor_iff_intertwinesTensoratorAt 𝒵₂ sectors _).mpr hs⟩
    intro s
    obtain ⟨g, hg, hC, hs⟩ := h s
    let g' := 𝒵₁.extendSectorUnitaries 𝒵₂ sectors (identities.indices sectors a s) g
    have hv := (𝒵₁.inducedUnitary_preservesUnit_iff 𝒵₂ sectors v g').mpr hg
    obtain ⟨k, hk⟩ := v.translate_surjective (𝒵₁.unitaryIntertwinerOfSectors 𝒵₂ sectors g' hv)
    refine ⟨k, ?_⟩
    rw [hk, 𝒵₁.sectorUnitariesOf_unitaryIntertwinerOfSectors]
    exact ⟨hC, hs⟩
  · rintro ⟨u, hu, ht⟩ s
    refine ⟨fun i => 𝒵₁.sectorUnitariesOf 𝒵₂ sectors u i.val,
      𝒵₁.restrict_components 𝒵₂ sectors v a C s (𝒵₁.sectorUnitariesOf 𝒵₂ sectors u) ⟨?_, hu, ?_⟩⟩
    · apply (𝒵₁.inducedUnitary_preservesUnit_iff 𝒵₂ sectors v _).mp
      rw [𝒵₁.directSumUnitary_sectorUnitariesOf, u.preservesUnit]
    · exact fun c _ => 𝒵₁.intertwinesTensoratorAt_of_tensor 𝒵₂ sectors u ht c

/-- With C trivial, existence of a unitary monoidal isomorphism is
equivalent to solvability of every finite system of these equations. -/
theorem iso_iff_finiteComponentEquations :
    Nonempty (𝒵₁.toQFTWithCylinderIdentities.Iso 𝒵₂.toQFTWithCylinderIdentities) ↔
      𝒵₁.FiniteComponentEquations 𝒵₂ sectors v (sectors.unitIndex spatial) (fun _ => True) := by
  rw [𝒵₁.finiteComponentEquations_iff 𝒵₂ sectors v _ _ (by simp)]
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨e.app, e.preservesUnit, e.natural⟩, trivial, e.tensor⟩
  · rintro ⟨u, _, ht⟩
    exact ⟨⟨u.app, u.preservesUnit, u.natural, 𝒵₁.comparison_even 𝒵₂ u, ht⟩⟩

end Realization
end Wormholes.TracePairingData
