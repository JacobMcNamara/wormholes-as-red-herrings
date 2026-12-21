module

public import Wormholes.PinPlusFinite
public import Wormholes.PinPlusLift
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The topology on the Pin⁺ group

Use the topology induced from all real linear coordinates on the
finite-dimensional Clifford algebra. This avoids choosing a norm on
that algebra. Multiplication is a finite sum in these coordinates and
inversion is the restriction of linear reversion.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {X : Type*} [TopologicalSpace X]

theorem scalarContinuous_bilinear {A B C : Type*}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    {u : X → A} {v : X → B}
    (hu : ∀ ℓ : A →ₗ[ℝ] ℝ, Continuous (fun x => ℓ (u x)))
    (hv : ∀ ℓ : B →ₗ[ℝ] ℝ, Continuous (fun x => ℓ (v x)))
    (b : A →ₗ[ℝ] B →ₗ[ℝ] C) (ℓ : C →ₗ[ℝ] ℝ) :
    Continuous (fun x => ℓ (b (u x) (v x))) := by
  let e := Module.finBasis ℝ A
  have he : (fun x => ℓ (b (u x) (v x))) =
      fun x => ∑ k, e.coord k (u x) * ℓ (b (e k) (v x)) := by
    funext x
    have h := congrArg (fun a => ℓ (b a (v x))) (e.sum_repr (u x))
    simpa only [Module.Basis.coord_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul] using h.symm
  rw [he]
  exact continuous_finsetSum _ fun k _ =>
    (hu (e.coord k)).mul (hv (ℓ.comp (b (e k))))

local notation "C[" Y "]" => CliffordAlgebra (form Y)

scoped instance pinPlusTopology (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : TopologicalSpace (pinPlus V) :=
  TopologicalSpace.induced
    (fun (x : pinPlus V) (ℓ : C[V] →ₗ[ℝ] ℝ) => ℓ x.val) inferInstance

theorem pinPlus_continuous_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (f : X → pinPlus V) :
    Continuous f ↔ ∀ ℓ : C[V] →ₗ[ℝ] ℝ, Continuous (fun x => ℓ (f x).val) :=
  continuous_induced_rng.trans continuous_pi_iff

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

scoped instance pinPlusT2 : T2Space (pinPlus V) := by
  apply T2Space.of_injective_continuous (f := fun (x : pinPlus V) (ℓ : C[V] →ₗ[ℝ] ℝ) => ℓ x.val)
  · intro x y h
    have := clifford_finite V
    apply Subtype.ext
    apply (Module.finBasis ℝ C[V]).eval_injective
    exact LinearMap.ext (fun ℓ => congrFun h ℓ)
  · exact continuous_induced_dom

scoped instance pinPlusTopologicalGroup : IsTopologicalGroup (pinPlus V) where
  continuous_mul := by
    have := clifford_finite V
    apply (pinPlus_continuous_iff _).mpr
    exact scalarContinuous_bilinear (u := fun x : pinPlus V × pinPlus V => x.1.val)
      (v := fun x => x.2.val) ((pinPlus_continuous_iff _).mp continuous_fst)
      ((pinPlus_continuous_iff _).mp continuous_snd) (LinearMap.mul ℝ C[V])
  continuous_inv := by
    apply (pinPlus_continuous_iff _).mpr
    exact fun ℓ => (pinPlus_continuous_iff (id : pinPlus V → pinPlus V)).mp
      continuous_id (ℓ.comp reverse)

theorem continuous_reflectionLift :
    Continuous (fun n : {v : V // ‖v‖ = 1} => reflectionLift n.val n.property) := by
  apply (pinPlus_continuous_iff _).mpr
  exact fun ℓ => (ℓ.comp (ι (form V))).continuous_of_finiteDimensional.comp continuous_subtype_val

end Wormholes.PinPlus
