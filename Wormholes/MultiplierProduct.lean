module

public import Wormholes.VonNeumannCategory
public import Wormholes.DaggerProduct

/-!
# Composition with a morphism of 𝒞_BU^vN

The operators T_A in (7.23) commute with right multiplication by
Hilbert–Schmidt morphisms. Thus T acts on a composite by acting
on its left factor. Taking adjoints gives the corresponding
identity on the right. These identities follow from membership
in the double commutant.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C E : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- A regular double-commutant multiplier acts on a product by acting on
its left factor. Both factors are arbitrary completed arrows. -/
theorem multiplier_compose {leftFamily₁ : bordisms.LeftFamily partitionFunction B C}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁)
    (f : bordisms.HSHom partitionFunction A B) (g : bordisms.HSHom partitionFunction E A) :
    leftFamily₁ E (compose partitionFunction traceFolds E A B f g) = compose partitionFunction traceFolds E A C
      (leftFamily₁ A f) g :=
  rightLinear_of_inBicommutant partitionFunction traceFolds hT g f

/-- Left multiplication by the multiplier's action is the composite of
the multiplier operator and the original left multiplication operator. -/
theorem multiplier_regularL {leftFamily₁ : bordisms.LeftFamily partitionFunction B C}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁)
    (f : bordisms.HSHom partitionFunction A B) (E : Obj) :
    compose partitionFunction traceFolds E A C (leftFamily₁ A f) =
      (leftFamily₁ E).comp (compose partitionFunction traceFolds E A B f) := by
  ext g
  exact (multiplier_compose partitionFunction traceFolds hT f g).symm

/-- Left multiplication by T_A f agrees with left multiplication
by f followed by T, for every auxiliary spatial manifold E. -/
theorem multiplier_regularL_family {leftFamily₁ : bordisms.LeftFamily partitionFunction B C}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁)
    (f : bordisms.HSHom partitionFunction A B) :
    regularL partitionFunction traceFolds (leftFamily₁ A f) = fun E =>
      (leftFamily₁ E).comp (regularL partitionFunction traceFolds f E) := by
  funext E
  exact multiplier_regularL partitionFunction traceFolds hT f E

/-- Regular left multiplication converts completed composition into
objectwise composition of the entire left-operator families. -/
theorem regularL_compose (f : bordisms.HSHom partitionFunction A B) (g : bordisms.HSHom partitionFunction B C) :
    regularL partitionFunction traceFolds (compose partitionFunction traceFolds A B C g f) =
      fun E => (regularL partitionFunction traceFolds g E).comp (regularL partitionFunction traceFolds f E) := by
  funext E
  ext h
  exact compose_assoc partitionFunction traceFolds g f h

/-- Balancing an arbitrary double-commutant multiplier across a dagger
product. This follows by taking the Hilbert adjoint of the actual regular
operator equality; it is not postulated for the abstract arrow calculus. -/
theorem multiplier_balance {leftFamily₁ : bordisms.LeftFamily partitionFunction B C}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁)
    (f : bordisms.HSHom partitionFunction A B) (g : bordisms.HSHom partitionFunction E C) :
    compose partitionFunction traceFolds E B A (bordisms.dagger partitionFunction f)
      (leftFamilyAdjoint partitionFunction leftFamily₁ E g) =
      compose partitionFunction traceFolds E C A (bordisms.dagger partitionFunction (leftFamily₁ A f)) g := by
  have h := congrArg ContinuousLinearMap.adjoint (multiplier_regularL partitionFunction traceFolds hT f E)
  rw [compose_adjoint, ContinuousLinearMap.adjoint_comp, compose_adjoint] at h
  exact (congrArg (fun F => F g) h).symm

/-- A composition of actual multiplier families acts by the successive
actions of those multipliers, and is again in the double commutant. -/
theorem multiplier_composite {leftFamily₁ : bordisms.LeftFamily partitionFunction A B} {leftFamily₂ :
    bordisms.LeftFamily partitionFunction B C}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁) (hU : InBicommutant partitionFunction
      traceFolds leftFamily₂) :
    InBicommutant partitionFunction traceFolds (fun E => (leftFamily₂ E).comp (leftFamily₁ E)) ∧
      ∀ (E : Obj) (x : bordisms.HSHom partitionFunction E A), ((leftFamily₂ E).comp (leftFamily₁ E)) x =
        leftFamily₂ E (leftFamily₁ E x) :=
  ⟨inBicommutant_comp partitionFunction traceFolds hT hU, fun _ _ => rfl⟩

end Wormholes.TracePairingData
