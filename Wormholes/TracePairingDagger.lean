module

public import Wormholes.Conjugation
public import Wormholes.TracePairingData

/-!
# Modular conjugation Ĵ on the two-boundary Hilbert spaces

Equation (7.14) sends |N⟩ ∈ ℋ_{B ⊔ Ā} to |N†⟩ ∈ ℋ_{A ⊔ B̄}.
By cyclicity and reality this map conjugates inner products.
On the completion it is the antiunitary adjoint of 𝒞_BU^HS.
See Appendix A for its relation to partial composition.

The antiunitary 𝒯̂ of (4.11) has a different type. It changes the
spatial manifold B to B̄ and acts on the full Hilbert spaces.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] {reflection : ReflectionData Closed Obj}
  (bordisms : TracePairingData reflection) {A B : Obj}

/-- The adjoint on bordisms, a bijection by (3.17) and involutivity. -/
def daggerEquiv (A B : Obj) : bordisms.Hom A B ≃ bordisms.Hom B A where
  toFun := bordisms.dag
  invFun := bordisms.dag
  left_inv := bordisms.invol
  right_inv := bordisms.invol

variable [CommMonoid Closed] [TopologicalSpace Closed] (partitionFunction : PartitionFunction reflection)

local notation "∣" N "⟩" => bordisms.ket partitionFunction N

theorem daggerEquiv_tracePairing (f g : bordisms.Hom A B) :
    (bordisms.homKernel partitionFunction B A).value (bordisms.daggerEquiv A B f) (bordisms.daggerEquiv A B g) =
      star ((bordisms.homKernel partitionFunction A B).value f g) := by
  rw [bordisms.homKernel_value, bordisms.homKernel_value]
  change partitionFunction.ζ (bordisms.tracePairing (bordisms.dag f) (bordisms.dag g)) = _
  rw [bordisms.tracePairing_dag, map_star]

/-- Modular conjugation (7.14) on the completion. -/
def dagger : bordisms.HSHom partitionFunction A B ≃ₗᵢ⋆[ℂ] bordisms.HSHom partitionFunction B A :=
  (bordisms.homKernel partitionFunction A B).conjugation (bordisms.homKernel partitionFunction B A)
    (bordisms.daggerEquiv A B)
    (bordisms.daggerEquiv_tracePairing partitionFunction)

@[simp] theorem dagger_ket (f : bordisms.Hom A B) :
    bordisms.dagger partitionFunction ∣f⟩ = ∣bordisms.dag f⟩ :=
  (bordisms.homKernel partitionFunction A B).conjugation_ket (bordisms.homKernel partitionFunction B A)
    (bordisms.daggerEquiv A B)
    (bordisms.daggerEquiv_tracePairing partitionFunction) f

theorem dagger_inner (x y : bordisms.HSHom partitionFunction A B) :
    inner ℂ (bordisms.dagger partitionFunction x) (bordisms.dagger partitionFunction y) = star (inner ℂ x y) :=
  (bordisms.homKernel partitionFunction A B).inner_conjugation (bordisms.homKernel partitionFunction B A)
    (bordisms.daggerEquiv A B)
    (bordisms.daggerEquiv_tracePairing partitionFunction) x y

theorem dagger_unique (U : bordisms.HSHom partitionFunction A B ≃ₗᵢ⋆[ℂ] bordisms.HSHom partitionFunction B A)
    (hU : ∀ f : bordisms.Hom A B, U ∣f⟩ = ∣bordisms.dag f⟩) :
    U = bordisms.dagger partitionFunction :=
  (bordisms.homKernel partitionFunction A B).conjugation_unique (bordisms.homKernel partitionFunction B A)
    (bordisms.daggerEquiv A B) (bordisms.daggerEquiv_tracePairing partitionFunction) U hU

@[simp] theorem dagger_symm :
    (bordisms.dagger partitionFunction (A := A) (B := B)).symm = bordisms.dagger partitionFunction := by
  apply bordisms.dagger_unique
  intro f
  rw [LinearIsometryEquiv.symm_apply_eq, bordisms.dagger_ket, bordisms.invol]

@[simp] theorem dagger_invol (x : bordisms.HSHom partitionFunction A B) : bordisms.dagger partitionFunction (bordisms.dagger partitionFunction x) = x := by
  exact (congrArg (fun U : bordisms.HSHom partitionFunction B A ≃ₗᵢ⋆[ℂ] bordisms.HSHom partitionFunction A B =>
    U (bordisms.dagger partitionFunction x)) (bordisms.dagger_symm partitionFunction).symm).trans
    (LinearIsometryEquiv.symm_apply_apply _ _)

end Wormholes.TracePairingData
