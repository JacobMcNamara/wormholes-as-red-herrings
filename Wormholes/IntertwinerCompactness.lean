module
public import Wormholes.ReconstructionStatements
public import Wormholes.UnitaryIntertwiners
public import Wormholes.CompactConstraints

/-!
# Compactness and the equations for a unitary isomorphism

Once we have a unitary intertwiner of the Euclidean evolution
operators sending 1 to 1 at ∅ under (4.9), all others are obtained by precomposition
with the compact group of such intertwiners of the first theory with
itself. The parity and tensor equations on vectors are closed in this
group. Compactness reduces their simultaneous solution to solving
every finite subsystem.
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


/-- Test equations are indexed by input vectors of the first realization. -/
inductive CompatibilityEquation where
  | parity (A : Obj) (x : 𝒵₁.evolution.stateSpace A)
  | tensor (A B : Obj) (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₁.evolution.stateSpace B)

def satisfies (v : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution) : 𝒵₁.CompatibilityEquation → Prop
  | .parity A x => v.app A ((𝒵₁.gradedTensor.grade A).parity x) = (𝒵₂.gradedTensor.grade A).parity (v.app A x)
  | .tensor A B x y =>
    v.app (disjointUnion.obj A B) (𝒵₁.gradedTensor.pure A B x y) = 𝒵₂.gradedTensor.pure A B (v.app A x)
      (v.app B y)

theorem closed_test (v : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution) (i : 𝒵₁.CompatibilityEquation) :
    IsClosed {g | 𝒵₁.satisfies 𝒵₂ (v.translate g) i} := by
  cases i with
  | parity A x =>
    exact isClosed_eq (v.continuous_translate A _)
      ((𝒵₂.gradedTensor.grade A).parity.continuous.comp (v.continuous_translate A x))
  | tensor A B x y =>
    have hc : Continuous (fun p : 𝒵₂.evolution.stateSpace A × 𝒵₂.evolution.stateSpace B =>
      𝒵₂.gradedTensor.pure A B p.1 p.2) := by
      fun_prop
    exact isClosed_eq (v.continuous_translate (disjointUnion.obj A B) _)
      (hc.comp ((v.continuous_translate A x).prodMk (v.continuous_translate B y)))

theorem compare_compact (v : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution)
    (C : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution → Prop)
    (hc : IsClosed {g | C (v.translate g)}) {ι : Type*} (tests : ι → 𝒵₁.CompatibilityEquation) :
    (∃ u : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution, C u ∧ ∀ i, 𝒵₁.satisfies 𝒵₂ u (tests i)) ↔
    ∀ s : Finset ι, ∃ u : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution, C u ∧ ∀ i ∈ s, 𝒵₁.satisfies 𝒵₂ u
      (tests i) := by
  let _ : CompactSpace (𝒵₁.evolution.SymmetryGroup 𝒵₁.evolution.bordismConstraints) :=
    𝒵₁.evolution.symmetryGroup_compactSpace 𝒵₁.evolution.bordismConstraints 𝒵₁.presentation
  constructor
  · rintro ⟨u, hu, he⟩ s
    exact ⟨u, hu, fun i _ => he i⟩
  · intro h
    have hh := compact_constraints (fun g => C (v.translate g)) hc
      (fun i g => 𝒵₁.satisfies 𝒵₂ (v.translate g) (tests i))
      (fun i => 𝒵₁.closed_test 𝒵₂ v (tests i))
    obtain ⟨g, hg, ht⟩ := hh.mpr (fun s => by
      obtain ⟨u, hu, he⟩ := h s
      obtain ⟨g, rfl⟩ := v.translate_surjective u
      exact ⟨g, hu, he⟩)
    exact ⟨v.translate g, hg, ht⟩

theorem iso_iff_equations :
    Nonempty (𝒵₁.toQFTWithCylinderIdentities.Iso 𝒵₂.toQFTWithCylinderIdentities) ↔
      ∃ v : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution, ∀ i, 𝒵₁.satisfies 𝒵₂ v i := by
  constructor
  · rintro ⟨u⟩
    refine ⟨⟨u.app, u.preservesUnit, u.natural⟩, ?_⟩
    rintro (⟨A,x⟩ | ⟨A,B,x,y⟩)
    · exact u.even A x
    · exact u.tensor A B x y
  · rintro ⟨v, hv⟩
    exact ⟨⟨v.app, v.preservesUnit, v.natural,
      fun A x => hv (.parity A x), fun A B x y => hv (.tensor A B x y)⟩⟩

end Realization
end Wormholes.TracePairingData
