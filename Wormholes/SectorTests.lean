module
public import Wormholes.IntertwinerCompactness
public import Wormholes.EuclideanEvolutionEquivalence
public import Wormholes.UnitaryAtEmpty

/-!
# It suffices to test the equations on images of minimal projectors

These images span a dense subspace of each extended Hilbert space by
(9.10). Continuity and linearity in each vector extend the equations
to the whole space. The compactness argument then lets us work with
finitely many equations at a time.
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


/-- Choose unitaries on the simple objects separately and normalize
the component at ∅. The resulting family preserves 1 and intertwines
all bordism operators. We impose compatibility with (4.9) in the next step. -/
theorem unitaryIntertwiner_exists : Nonempty (𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution) := by
  obtain ⟨u, hu⟩ := EuclideanEvolution.exists_op_equiv 𝒵₁.presentation 𝒵₂.presentation identities.traceFolds
  obtain ⟨v, hv, hn⟩ := EuclideanEvolution.normalize_natural 𝒵₁.evolution 𝒵₂.evolution u hu
  exact ⟨⟨v, hv, hn⟩⟩

/-- The vector belongs to im 𝒵(P) for some minimal projector P ∈ 𝒜_A. -/
def FixedByMinimalProjector (A : Obj) (x : 𝒵₁.evolution.stateSpace A) : Prop :=
  ∃ leftFamily : bordisms.LeftFamily partitionFunction A A, ∃ hp : MinimalProjector partitionFunction
    identities.traceFolds leftFamily,
    𝒵₁.extended hp.1.mem x = x

def OnMinimalImages : 𝒵₁.CompatibilityEquation → Prop
  | .parity A x => 𝒵₁.FixedByMinimalProjector A x
  | .tensor A B x y => 𝒵₁.FixedByMinimalProjector A x ∧ 𝒵₁.FixedByMinimalProjector B y

theorem ext_on_sectors {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : Obj) (L T : 𝒵₁.evolution.stateSpace A →L[ℂ] Y) (h : ∀ x, 𝒵₁.FixedByMinimalProjector A x → L x = T x) :
    L = T := by
  let W := LinearMap.ker (L - T).toLinearMap
  have hc : IsClosed (W : Set (𝒵₁.evolution.stateSpace A)) := (L-T).isClosed_ker
  have ht : W = ⊤ := by
    apply EuclideanEvolution.dense_sector_vectors 𝒵₁.presentation identities.traceFolds A _ hc
    intro p hp x hx
    change L x - T x = 0
    exact sub_eq_zero.mpr (h x ⟨p, hp, hx⟩)
  ext x
  have hx : x ∈ W := by rw [ht]; exact Submodule.mem_top
  exact sub_eq_zero.mp (show L x - T x = 0 from hx)

theorem all_of_tests_on_sectors (v : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution)
    (h : ∀ t : {i : 𝒵₁.CompatibilityEquation // 𝒵₁.OnMinimalImages i}, 𝒵₁.satisfies 𝒵₂ v t.val) :
    ∀ t : 𝒵₁.CompatibilityEquation, 𝒵₁.satisfies 𝒵₂ v t := by
  let u := fun A => (v.app A).toContinuousLinearEquiv.toContinuousLinearMap
  rintro (⟨A,x⟩ | ⟨A,B,x,y⟩)
  · exact DFunLike.congr_fun (𝒵₁.ext_on_sectors A
      ((u A).comp (𝒵₁.gradedTensor.grade A).parity.toContinuousLinearEquiv.toContinuousLinearMap)
      ((𝒵₂.gradedTensor.grade A).parity.toContinuousLinearEquiv.toContinuousLinearMap.comp (u A))
      (fun a ha => h ⟨.parity A a, ha⟩)) x
  · refine DFunLike.congr_fun (𝒵₁.ext_on_sectors A
      ((u (disjointUnion.obj A B)).comp ((𝒵₁.gradedTensor.pure A B).flip y))
      (((𝒵₂.gradedTensor.pure A B).flip (u B y)).comp (u A)) ?_) x
    intro a ha
    exact DFunLike.congr_fun (𝒵₁.ext_on_sectors B
      ((u (disjointUnion.obj A B)).comp (𝒵₁.gradedTensor.pure A B a))
      ((𝒵₂.gradedTensor.pure A B (u A a)).comp (u B))
      (fun b hb => h ⟨.tensor A B a b, ha, hb⟩)) y

/-- The remaining local feasibility question in the uniqueness problem. -/
def FinitelyCompatible : Prop :=
  ∀ s : Finset {i : 𝒵₁.CompatibilityEquation // 𝒵₁.OnMinimalImages i},
    ∃ v : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution, ∀ t ∈ s, 𝒵₁.satisfies 𝒵₂ v t.val

theorem iso_iff_finiteCompatibility :
    Nonempty (𝒵₁.toQFTWithCylinderIdentities.Iso 𝒵₂.toQFTWithCylinderIdentities) ↔ 𝒵₁.FinitelyCompatible 𝒵₂ := by
  rw [𝒵₁.iso_iff_equations]
  constructor
  · rintro ⟨v, hv⟩ s
    exact ⟨v, fun i _ => hv i.val⟩
  · intro h
    obtain ⟨u⟩ := 𝒵₁.unitaryIntertwiner_exists 𝒵₂
    obtain ⟨v, _, hv⟩ := (𝒵₁.compare_compact 𝒵₂ u (fun _ => True)
      (by simp) (fun t : {i : 𝒵₁.CompatibilityEquation // 𝒵₁.OnMinimalImages i} => t.val)).mpr (fun s => by
        obtain ⟨v, hv⟩ := h s
        exact ⟨v, trivial, hv⟩)
    exact ⟨v, 𝒵₁.all_of_tests_on_sectors 𝒵₂ v hv⟩

end Realization
end Wormholes.TracePairingData
