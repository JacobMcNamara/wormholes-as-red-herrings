module
public import Wormholes.FiniteSectorEquations
public import Wormholes.SymmetryDisplacement

/-!
# Finite-dimensional unitary variables for the invariant-vector problem

The test set uses finitely many unitary blocks, and displacement of the
specified vector needs only the one further block of its minimal summand.
The positive lower bound on displacement still has to work for every
finite collection.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData
universe h h'
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace Realization
variable {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction)

variable (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)
open EuclideanEvolution


theorem finiteDisplacement_iff_blocks (B : Obj) (x : 𝒵.evolution.stateSpace B) :
    𝒵.FiniteDisplacement B x ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ s : 𝒵.FiniteEquations, ∃ g : 𝒵.SectorUnitaries 𝒵 sectors,
      𝒵.sectorEquations 𝒵 sectors s g ∧ ε ≤ dist (𝒵.inducedUnitary 𝒵 sectors g B x) x := by
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun s => ?_⟩
    obtain ⟨u, hu, ht⟩ := h s
    exact ⟨_, 𝒵.constraints_sectorUnitariesOf 𝒵 sectors u s ht, by rw [𝒵.directSumUnitary_sectorUnitariesOf]; exact hu⟩
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun s => ?_⟩
    obtain ⟨g, ⟨hv, ht⟩, hu⟩ := h s
    exact ⟨𝒵.unitaryIntertwinerOfSectors 𝒵 sectors g hv, hu, fun i hi =>
      (𝒵.satisfies_unitaryIntertwinerOfSectors 𝒵 sectors g hv i.val).mpr (ht i hi)⟩

def displacementSectors (s : 𝒵.FiniteEquations) (i : sectors.Index) : Finset sectors.Index := by
  classical
  exact insert i (𝒵.relevant 𝒵 sectors s)

def FiniteSectorDisplacement (B : Obj) (x : 𝒵.evolution.stateSpace B) : Prop :=
  ∃ (i : sectors.Index) (ε : ℝ), 0 < ε ∧ ∀ s : 𝒵.FiniteEquations,
    ∃ v : 𝒵.FiniteSectorUnitaries 𝒵 sectors (𝒵.displacementSectors sectors s i),
      𝒵.sectorEquations 𝒵 sectors s (𝒵.extendSectorUnitaries 𝒵 sectors _ v) ∧
      ε ≤ dist (𝒵.inducedUnitary 𝒵 sectors (𝒵.extendSectorUnitaries 𝒵 sectors _ v) B x) x

theorem finiteDisplacement_iff_finiteSectorDisplacement (B : Obj) (x : 𝒵.evolution.stateSpace B)
    (hx : 𝒵.FixedByMinimalProjector B x) :
    𝒵.FiniteDisplacement B x ↔ 𝒵.FiniteSectorDisplacement sectors B x := by
  classical
  rw [𝒵.finiteDisplacement_iff_blocks sectors]
  constructor
  · rintro ⟨ε, hε, h⟩
    obtain ⟨p, hp, hf⟩ := hx
    obtain ⟨i, hi⟩ := directSumUnitary_local 𝒵.presentation 𝒵.presentation sectors B p hp x hf
    refine ⟨i, ε, hε, fun s => ?_⟩
    obtain ⟨g, hg, hd⟩ := h s
    let T := 𝒵.displacementSectors sectors s i
    let v : 𝒵.FiniteSectorUnitaries 𝒵 sectors T := fun j => g j.val
    let g' := 𝒵.extendSectorUnitaries 𝒵 sectors T v
    have ht (j) (hj : j ∈ T) : g j = g' j :=
      (𝒵.extendSectorUnitaries_apply 𝒵 sectors T v j hj).symm
    refine ⟨v, ?_, ?_⟩
    · have hm : 𝒵.Matches 𝒵 sectors (𝒵.relevant 𝒵 sectors s) g g' :=
        fun j hj => ht j (Finset.mem_insert_of_mem hj)
      exact (Classical.choose_spec (𝒵.constraints_finite 𝒵 sectors s) g g' hm).mp hg
    · have he := hi g g' (ht i (Finset.mem_insert_self _ _))
      rw [he] at hd
      exact hd
  · rintro ⟨i, ε, hε, h⟩
    refine ⟨ε, hε, fun s => ?_⟩
    obtain ⟨v, hv⟩ := h s
    exact ⟨_, hv⟩

theorem invariantStates_iff_finiteSectorDisplacement :
    𝒵.InvariantStates ↔ ∀ B (x : 𝒵.evolution.stateSpace B), 𝒵.FixedByMinimalProjector B x →
      x ∉ preparedSubspace (𝒵.evolution.prepare B) → 𝒵.FiniteSectorDisplacement sectors B x := by
  rw [𝒵.invariantStates_iff_finiteDisplacement]
  exact ⟨fun h B x hx hn => (𝒵.finiteDisplacement_iff_finiteSectorDisplacement sectors B x hx).mp (h B x hx hn),
    fun h B x hx hn => (𝒵.finiteDisplacement_iff_finiteSectorDisplacement sectors B x hx).mpr (h B x hx hn)⟩

end Realization
end Wormholes.TracePairingData
