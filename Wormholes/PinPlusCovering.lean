module

public import Wormholes.PinPlusTopology
public import Wormholes.PinPlusCompact
public import Wormholes.PinPlusSmooth
public import Mathlib.Topology.Covering.Quotient

/-!
# The Pin⁺ projection is a topological double cover

Use the operator topology on the orthogonal group. Every coordinate
of the orthogonal action is a quadratic function on the Clifford
algebra. Compactness of the source gives the quotient property.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

local notation "C[" X "]" => CliffordAlgebra (form X)
local notation "i" => ι (form V)

variable [FiniteDimensional ℝ V]

open Topology
local notation "π₊" => pinProjection V

scoped instance orthogonalTopology (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    TopologicalSpace (V ≃ₗᵢ[ℝ] V) :=
  TopologicalSpace.induced (fun f : V ≃ₗᵢ[ℝ] V => f.toLinearIsometry.toContinuousLinearMap) inferInstance

scoped instance orthogonalT2 : T2Space (V ≃ₗᵢ[ℝ] V) := by
  apply T2Space.of_injective_continuous
    (f := fun f : V ≃ₗᵢ[ℝ] V => f.toLinearIsometry.toContinuousLinearMap)
  · intro f g h
    exact LinearIsometryEquiv.ext fun v => DFunLike.congr_fun h v
  · exact continuous_induced_dom

theorem continuous_of_scalar_coordinates {X : Type*} [TopologicalSpace X] (u : X → V)
    (h : ∀ ℓ : V →ₗ[ℝ] ℝ, Continuous (fun x => ℓ (u x))) : Continuous u := by
  let e := Module.finBasis ℝ V
  have he : u = fun x => ∑ k, e.coord k (u x) • e k := funext fun x => (e.sum_repr (u x)).symm
  rw [he]
  exact continuous_finsetSum _ fun k _ => (h (e.coord k)).smul continuous_const

theorem pinProjection_continuous : Continuous (pinProjection V) := by
  apply continuous_induced_rng.mpr
  apply continuous_clm_apply.mpr
  intro v
  change Continuous (fun x : pinPlus V => π₊ x v)
  have := clifford_finite V
  have hc := (pinPlus_continuous_iff (id : pinPlus V → pinPlus V)).mp continuous_id
  apply continuous_of_scalar_coordinates
  intro ℓ
  let b : C[V] →ₗ[ℝ] C[V] := (LinearMap.mul ℝ C[V]).flip (i v) ∘ₗ involute.toLinearMap
  have hu (g : C[V] →ₗ[ℝ] ℝ) : Continuous (fun x : pinPlus V => g (b x.val)) :=
    hc (g.comp b)
  have hw (g : C[V] →ₗ[ℝ] ℝ) : Continuous (fun x : pinPlus V => g (reverse x.val)) :=
    hc (g.comp reverse)
  have h := scalarContinuous_bilinear hu hw (LinearMap.mul ℝ C[V]) (ℓ.comp (i).leftInverse)
  change Continuous (fun x : pinPlus V =>
    ℓ ((i).leftInverse (involute x.val * i v * reverse x.val))) at h
  simpa only [pinProjection_action, LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr vector_injective)] using h

theorem pinProjection_discrete_kernel :
    IsDiscrete ((pinProjection V).ker : Set (pinPlus V)) := by
  apply Set.Finite.isDiscrete
  have hf : ({(1 : C[V]), -1} : Set C[V]).Finite :=
    (Set.finite_singleton _).insert _
  refine (hf.preimage (f := fun x : pinPlus V => x.val) Subtype.val_injective.injOn).subset ?_
  intro x hx
  exact (pinProjection_kernel x).mp hx

variable [Nontrivial V]

scoped instance pinPlusCompact : CompactSpace (pinPlus V) :=
  pinPlus_compact (continuous_reflectionLift V)

theorem pinProjection_covering : IsCoveringMap (pinProjection V) := by
  have hc := pinProjection_continuous (V := V)
  have hq := hc.isClosedMap.isQuotientMap hc pinProjection_surjective
  exact (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    pinProjection_discrete_kernel).isCoveringMap

end Wormholes.PinPlus
