module
public import Wormholes.SpatialLimit
public import Wormholes.KernelEmbedding

/-!
# Hilbert spaces, Euclidean evolution operators and the inclusion ℋ_B → ℋ̃_B

`EuclideanEvolution` specifies the Hilbert spaces, identification at ∅
and Euclidean evolution operators of Definition 4.6, with composition,
adjoints, the prescribed
partition function on closed manifolds and non-degeneracy (4.8).
The tensor structure of a QFT is supplied separately.

The universal construction of §5.1 gives one such dagger functor
on ℋ_B. In any unitary QFT with the same ζ, |M⟩ ↦ M̂(1) extends
to an isometry into the full Hilbert space ℋ̃_B. Its range is
the closed span of states prepared by Euclidean 𝓧-manifolds.
-/
@[expose] public noncomputable section
open Filter
open scoped Topology
namespace Wormholes.TracePairingData

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B : Obj}

/-- The Hilbert spaces `H B` and operators `op N`, with `emptyUnitary` the
identification at ∅. For a QFT, read these as ℋ̃_B and N̂. For the
universal construction they act on ℋ_B. In `nondegenerate` the limit is
taken on each vector as β ↓ 0. -/
structure EuclideanEvolution (spatial : bordisms.SpatialData) (partitionFunction :
    PartitionFunction reflection) (cylinders : bordisms.CylinderSemigroup) where
  stateSpace : Obj → Type h
  [normed : ∀ A, NormedAddCommGroup (stateSpace A)]
  [innerSpace : ∀ A, InnerProductSpace ℂ (stateSpace A)]
  [complete : ∀ A, CompleteSpace (stateSpace A)]
  /-- The identification with ℂ at ∅ in (4.9). -/
  emptyUnitary : stateSpace spatial.empty ≃ₗᵢ[ℂ] ℂ
  /-- The bounded operator N̂ assigned to a bordism N, (4.6). -/
  op : {A B : Obj} → bordisms.Hom A B → stateSpace A →L[ℂ] stateSpace B
  /-- Functoriality (4.7). -/
  comp : ∀ {A B C} (g : bordisms.Hom B C) (f : bordisms.Hom A B),
    op (bordisms.comp g f) = (op g).comp (op f)
  /-- Unitarity on bordisms, (4.10). -/
  adjoint : ∀ {A B} (f : bordisms.Hom A B), op (bordisms.dag f) = (op f).adjoint
  /-- A closed manifold M acts by multiplication by ζ(M) on ℂ. -/
  scalar : ∀ f : bordisms.Hom spatial.empty spatial.empty, op f =
    partitionFunction.ζ (spatial.closed f) • ContinuousLinearMap.id ℂ (stateSpace spatial.empty)
  /-- Non-degeneracy (4.8). For every x ∈ ℋ̃_B the vectors
  Ĉ_B(β)x converge in norm to x as β ↓ 0. The filter `𝓝[>] 0`
  restricts β to positive values. This is strong operator convergence. -/
  nondegenerate : ∀ B (x : stateSpace B), Tendsto (fun β => op (cylinders.cyl B β) x) (𝓝[>] 0) (𝓝 x)

attribute [instance] EuclideanEvolution.normed EuclideanEvolution.innerSpace EuclideanEvolution.complete

variable (spatial : bordisms.SpatialData) (partitionFunction : PartitionFunction reflection) (cylinders :
  bordisms.CylinderSemigroup)

/-- The Hilbert spaces and Euclidean evolution operators of the universal
construction (§5.1), for the partition function ζ. -/
def universalEvolution (traceFolds : bordisms.TraceFolds) : EuclideanEvolution spatial partitionFunction
    cylinders where
  stateSpace B := (partitionFunction.kernel B).Hilbert
  emptyUnitary := spatial.emptyUnitary partitionFunction
  op := spatial.action partitionFunction traceFolds
  comp := spatial.action_comp partitionFunction traceFolds
  adjoint := spatial.action_dagger partitionFunction traceFolds
  scalar := spatial.action_closed partitionFunction traceFolds
  nondegenerate := spatial.action_cylinder_strong partitionFunction traceFolds cylinders

theorem zeta_trace_empty (f : bordisms.Hom spatial.empty spatial.empty) :
    partitionFunction.ζ (bordisms.bordismTrace f) = partitionFunction.ζ (spatial.closed f) := by
  let e := spatial.closed.symm 1
  have hd : bordisms.dag e = e := by
    have hh := bordisms.reverse e (bordisms.dag e)
    rw [bordisms.invol, spatial.unit_in, bordisms.invol] at hh
    exact hh.symm
  have H := congrArg partitionFunction.ζ (spatial.closed_gram e f)
  rw [tracePairing, hd, spatial.unit_in, map_mul, map_star] at H
  simpa [e] using H

namespace EuclideanEvolution
variable {spatial partitionFunction cylinders} (evolution : EuclideanEvolution spatial partitionFunction
  cylinders)

/-- The preimage of 1 under the identification at ∅. Thus writing
M̂(1) retains the identification ℋ̃_∅ ≃ ℂ that (4.9) suppresses. -/
def one : evolution.stateSpace spatial.empty := evolution.emptyUnitary.symm 1

theorem norm_one : ‖evolution.one‖ = 1 := by simp [one]

/-- The state M̂(1) prepared by M : ∅ ⟶ B, as in §5.3. -/
def prepare (B : Obj) (M : reflection.Filling B) : evolution.stateSpace B :=
  evolution.op ((spatial.prepare B).symm M) evolution.one

theorem prepare_gram (B : Obj) (M N : reflection.Filling B) :
    inner ℂ (evolution.prepare B M) (evolution.prepare B N) = (partitionFunction.kernel B).value M N := by
  let f := (spatial.prepare B).symm M
  let g := (spatial.prepare B).symm N
  change inner ℂ (evolution.op f evolution.one) (evolution.op g evolution.one) = _
  rw [← ContinuousLinearMap.adjoint_inner_right, ← evolution.adjoint,
    ← ContinuousLinearMap.comp_apply, ← evolution.comp, evolution.scalar, smul_apply,
    ContinuousLinearMap.id_apply, inner_smul_right, inner_self_eq_norm_sq_to_K,
    evolution.norm_one, partitionFunction.kernel_value, spatial.overlap_eq_gram, tracePairing,
      zeta_trace_empty spatial]
  simp [f, g]

def inclusion (B : Obj) : (partitionFunction.kernel B).Hilbert →ₗᵢ[ℂ] evolution.stateSpace B :=
  realizationEmbedding (partitionFunction.kernel B) (evolution.prepare B) (evolution.prepare_gram B)

@[simp] theorem inclusion_ket (B : Obj) (M : reflection.Filling B) :
    evolution.inclusion B ((partitionFunction.kernel B).ket M) = evolution.prepare B M :=
  realizationEmbedding_ket _ _ _ M

theorem inclusion_range (B : Obj) :
    (evolution.inclusion B).toLinearMap.range = preparedSubspace (evolution.prepare B) :=
  range_realizationEmbedding _ _ _

theorem op_prepare (f : bordisms.Hom A B) (M : reflection.Filling A) :
    evolution.op f (evolution.prepare A M) = evolution.prepare B (spatial.actFilling f M) := by
  simp only [prepare, SpatialData.actFilling, Equiv.symm_apply_apply, evolution.comp,
    ContinuousLinearMap.comp_apply]

/-- The canonical Hilbert subspaces form a natural subrepresentation.
No density of the preparations in the ambient theory is used. -/
theorem inclusion_natural (traceFolds : bordisms.TraceFolds) (f : bordisms.Hom A B) :
    (evolution.op f).comp (evolution.inclusion A).toContinuousLinearMap =
      (evolution.inclusion B).toContinuousLinearMap.comp (spatial.action partitionFunction traceFolds f) := by
  apply ContinuousLinearMap.ext_on (partitionFunction.kernel A).dense_span_ket
  rintro _ ⟨M, rfl⟩
  change evolution.op f (evolution.inclusion A ((partitionFunction.kernel A).ket M)) =
    evolution.inclusion B (spatial.action partitionFunction traceFolds f ((partitionFunction.kernel A).ket M))
  rw [evolution.inclusion_ket, spatial.action_ket, evolution.inclusion_ket, evolution.op_prepare]

end EuclideanEvolution
end Wormholes.TracePairingData
