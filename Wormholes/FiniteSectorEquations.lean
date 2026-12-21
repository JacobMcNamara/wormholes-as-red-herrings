module
public import Wormholes.RecoverSectorUnitaries
public import Wormholes.FiniteComponents

/-!
# Finitely many equations involve only finitely many μ

For x ∈ ℋ̃_A fixed by a Hilbert–Schmidt projector, the decomposition
into images of minimal projectors shows that the image of x under the
direct sum of the g_μ depends on only finitely many μ. Apply this
also to (−1)^F x, to 1 ∈ ℋ̃_∅ and to tensor products. This reduces
each finite collection of equations for a unitary isomorphism of
QFTs to a finite product of spaces of unitaries.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData
universe h h'
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace Realization
variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
  (𝒵₂ : Realization.{h'} identities partitionFunction)

variable (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)
open EuclideanEvolution


def Matches (s : Finset sectors.Index) (g g' : 𝒵₁.SectorUnitaries 𝒵₂ sectors) : Prop :=
  ∀ i ∈ s, g i = g' i

theorem directSumUnitary_finite (A : Obj) (x : 𝒵₁.evolution.stateSpace A) (hx : 𝒵₁.FixedByHSProjector A x) :
    ∃ s : Finset sectors.Index, ∀ g g', 𝒵₁.Matches 𝒵₂ sectors s g g' →
      𝒵₁.inducedUnitary 𝒵₂ sectors g A x = 𝒵₁.inducedUnitary 𝒵₂ sectors g' A x := by
  classical
  obtain ⟨n, v, hv, hsum⟩ := 𝒵₁.finite_components A x hx
  have hlocal (j : Fin n) : ∃ i, ∀ g g' : 𝒵₁.SectorUnitaries 𝒵₂ sectors, g i = g' i →
      𝒵₁.inducedUnitary 𝒵₂ sectors g A (v j) = 𝒵₁.inducedUnitary 𝒵₂ sectors g' A (v j) := by
    obtain ⟨p, hp, hfix⟩ := hv j
    exact directSumUnitary_local 𝒵₁.presentation 𝒵₂.presentation sectors A p hp (v j) hfix
  choose k hk using hlocal
  refine ⟨Finset.univ.image k, fun g g' h => ?_⟩
  rw [← hsum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j hj => hk j g g' (h (k j) (Finset.mem_image_of_mem k hj))

theorem sectorEquation_finite (i : {i : 𝒵₁.CompatibilityEquation // 𝒵₁.OnMinimalImages i}) :
    ∃ s : Finset sectors.Index, ∀ g g', 𝒵₁.Matches 𝒵₂ sectors s g g' →
      (𝒵₁.sectorEquation 𝒵₂ sectors g i.val ↔ 𝒵₁.sectorEquation 𝒵₂ sectors g' i.val) := by
  classical
  obtain ⟨⟨A,x⟩ | ⟨A,B,x,y⟩, hi⟩ := i
  · have hx := 𝒵₁.fixedByHSProjector_of_fixedByMinimalProjector A x hi
    obtain ⟨s, hs⟩ := 𝒵₁.directSumUnitary_finite 𝒵₂ sectors A x hx
    obtain ⟨t, ht⟩ := 𝒵₁.directSumUnitary_finite 𝒵₂ sectors A _ (𝒵₁.fixedByHSProjector_parity A x hx)
    refine ⟨s ∪ t, fun g g' h => ?_⟩
    simp only [sectorEquation]
    rw [hs g g' (fun j hj => h j (Finset.mem_union_left t hj)),
      ht g g' (fun j hj => h j (Finset.mem_union_right s hj))]
  · have hx := 𝒵₁.fixedByHSProjector_of_fixedByMinimalProjector A x hi.1
    have hy := 𝒵₁.fixedByHSProjector_of_fixedByMinimalProjector B y hi.2
    obtain ⟨s, hs⟩ := 𝒵₁.directSumUnitary_finite 𝒵₂ sectors A x hx
    obtain ⟨t, ht⟩ := 𝒵₁.directSumUnitary_finite 𝒵₂ sectors B y hy
    obtain ⟨u, hu⟩ := 𝒵₁.directSumUnitary_finite 𝒵₂ sectors _ _ (𝒵₁.fixedByHSProjector_pure A B x y hx hy)
    refine ⟨s ∪ t ∪ u, fun g g' h => ?_⟩
    simp only [sectorEquation]
    rw [hs g g' (fun j hj => h j (by simp [hj])),
      ht g g' (fun j hj => h j (by simp [hj])), hu g g' (fun j hj => h j (by simp [hj]))]

theorem constraints_finite (tests : 𝒵₁.FiniteEquations) :
    ∃ s : Finset sectors.Index, ∀ g g', 𝒵₁.Matches 𝒵₂ sectors s g g' →
      (𝒵₁.sectorEquations 𝒵₂ sectors tests g ↔ 𝒵₁.sectorEquations 𝒵₂ sectors tests g') := by
  classical
  obtain ⟨s, hs⟩ := 𝒵₁.directSumUnitary_finite 𝒵₂ sectors _ _ 𝒵₁.fixedByHSProjector_one
  choose k hk using 𝒵₁.sectorEquation_finite 𝒵₂ sectors
  refine ⟨s ∪ tests.biUnion k, fun g g' h => ?_⟩
  unfold sectorEquations
  rw [hs g g' (fun j hj => h j (Finset.mem_union_left _ hj))]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  exact hk i g g' fun j hj => h j
    (Finset.mem_union_right s (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩))

/-- The finite set of μ for these equations, including the condition at ∅. -/
def relevant (tests : 𝒵₁.FiniteEquations) : Finset sectors.Index :=
  Classical.choose (𝒵₁.constraints_finite 𝒵₂ sectors tests)

theorem restrict_constraints (tests : 𝒵₁.FiniteEquations) (g : 𝒵₁.SectorUnitaries 𝒵₂ sectors) :
    𝒵₁.sectorEquations 𝒵₂ sectors tests g ↔ 𝒵₁.sectorEquations 𝒵₂ sectors tests
      (𝒵₁.extendSectorUnitaries 𝒵₂ sectors (𝒵₁.relevant 𝒵₂ sectors tests) (fun i => g i.val)) := by
  apply Classical.choose_spec (𝒵₁.constraints_finite 𝒵₂ sectors tests)
  intro i hi
  exact (𝒵₁.extendSectorUnitaries_apply 𝒵₂ sectors (𝒵₁.relevant 𝒵₂ sectors tests) (fun j => g j.val) i hi).symm

/-- Each finite system admits a solution for the g_μ with μ in
the corresponding finite set. `iso_iff_finiteSectorEquations` gives
an equivalent condition for an isomorphism of the two QFTs. -/
def FiniteSectorEquations : Prop :=
  ∀ tests : 𝒵₁.FiniteEquations, ∃ v : 𝒵₁.FiniteSectorUnitaries 𝒵₂ sectors (𝒵₁.relevant 𝒵₂ sectors tests),
    𝒵₁.sectorEquations 𝒵₂ sectors tests (𝒵₁.extendSectorUnitaries 𝒵₂ sectors _ v)

theorem iso_iff_finiteSectorEquations :
    Nonempty (𝒵₁.toQFTWithCylinderIdentities.Iso 𝒵₂.toQFTWithCylinderIdentities) ↔
      𝒵₁.FiniteSectorEquations 𝒵₂ sectors := by
  rw [𝒵₁.iso_iff_finiteCompatibility, 𝒵₁.finiteCompatibility_iff_blocks 𝒵₂ sectors]
  constructor
  · intro h tests
    obtain ⟨g, hg⟩ := h tests
    exact ⟨fun i => g i.val, (𝒵₁.restrict_constraints 𝒵₂ sectors tests g).mp hg⟩
  · intro h tests
    obtain ⟨v, hv⟩ := h tests
    exact ⟨_, hv⟩

end Realization
end Wormholes.TracePairingData
