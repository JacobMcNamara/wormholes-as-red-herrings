module

public import Wormholes.TensorArrows
public import Wormholes.DoubleCommutant
public import Wormholes.KetUnitary

/-!
# Partial composition, (7.8)–(7.13) and (A.37)

Let N : X ⟶ A ⊔ C. To compose f : A ⟶ B with N along A, regard
N as X ⊔ C̄ ⟶ A, compose with f, and use the inverse identification.
This gives `composeLeft`. For `composeRight` interchange A and C.
There is no identity bordism to use on the component left fixed.

Here `inputWithRightDual X C` and `inputWithLeftDual X A` denote the
new incoming boundaries. In `KetBoundaryIsos.partialComposition`
they are X ⊔ C̄ and X ⊔ Ā, respectively. We prove that both
identifications induce unitaries on the Hilbert–Schmidt morphisms.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.TensorData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}

/-- Partial duality followed by the identification using ρ, in both
orders of the outgoing components. The equalities are equalities of
closed bordisms in (3.29), before applying the partition function. -/
structure PartialComposition (disjointUnion : bordisms.TensorData) where
  inputWithRightDual : Obj → Obj → Obj
  dualizeRightOutput : ∀ X A C, bordisms.Hom X (disjointUnion.obj A C) ≃ bordisms.Hom (inputWithRightDual X C) A
  tracePairing_dualizeRightOutput : ∀ {X A C} (x y : bordisms.Hom X (disjointUnion.obj A C)),
    bordisms.tracePairing (dualizeRightOutput X A C x) (dualizeRightOutput X A C y) = bordisms.tracePairing x y
  inputWithLeftDual : Obj → Obj → Obj
  dualizeLeftOutput : ∀ X A C, bordisms.Hom X (disjointUnion.obj A C) ≃ bordisms.Hom (inputWithLeftDual X A) C
  tracePairing_dualizeLeftOutput : ∀ {X A C} (x y : bordisms.Hom X (disjointUnion.obj A C)),
    bordisms.tracePairing (dualizeLeftOutput X A C x) (dualizeLeftOutput X A C y) = bordisms.tracePairing x y

namespace PartialComposition

variable {disjointUnion : bordisms.TensorData} (L : disjointUnion.PartialComposition) {X Y A B C E : Obj}

/-- Partial composition along A with C fixed. -/
def composeLeft (f : bordisms.Hom A B) (x : bordisms.Hom X (disjointUnion.obj A C)) : bordisms.Hom X
    (disjointUnion.obj B C) :=
  (L.dualizeRightOutput X B C).symm (bordisms.comp f (L.dualizeRightOutput X A C x))

/-- Partial composition along C with A fixed. -/
def composeRight (g : bordisms.Hom C E) (x : bordisms.Hom X (disjointUnion.obj A C)) : bordisms.Hom X
    (disjointUnion.obj A E) :=
  (L.dualizeLeftOutput X A E).symm (bordisms.comp g (L.dualizeLeftOutput X A C x))

/-- Compatibility of partial gluing with disjoint union and with incoming
composition. These laws use no identity bordism or operator assumptions. -/
structure Gluing : Prop where
  composeLeft_composeRight : ∀ {X A B C E} (f : bordisms.Hom A B) (g : bordisms.Hom C E)
    (x : bordisms.Hom X (disjointUnion.obj A C)),
    L.composeLeft f (L.composeRight g x) = bordisms.comp (disjointUnion.pair f g) x
  composeRight_composeLeft : ∀ {X A B C E} (f : bordisms.Hom A B) (g : bordisms.Hom C E)
    (x : bordisms.Hom X (disjointUnion.obj A C)),
    L.composeRight g (L.composeLeft f x) = bordisms.comp (disjointUnion.pair f g) x
  composeLeft_comp : ∀ {X Y A B C} (f : bordisms.Hom A B) (x : bordisms.Hom X (disjointUnion.obj A C))
    (y : bordisms.Hom Y X),
    L.composeLeft f (bordisms.comp x y) = bordisms.comp (L.composeLeft f x) y
  composeRight_comp : ∀ {X Y A C E} (g : bordisms.Hom C E) (x : bordisms.Hom X (disjointUnion.obj A C))
    (y : bordisms.Hom Y X),
    L.composeRight g (bordisms.comp x y) = bordisms.comp (L.composeRight g x) y

variable [TopologicalSpace Closed] (partitionFunction : PartitionFunction reflection)

local notation "∣" N "⟩" => bordisms.ket partitionFunction N

theorem dualizeRightOutput_kernel (x y : bordisms.Hom X (disjointUnion.obj A C)) :
    (bordisms.homKernel partitionFunction X (disjointUnion.obj A C)).value x y =
      (bordisms.homKernel partitionFunction (L.inputWithRightDual X C) A).value (L.dualizeRightOutput X A C x)
        (L.dualizeRightOutput X A C y) := by
  rw [bordisms.homKernel_value, bordisms.homKernel_value, L.tracePairing_dualizeRightOutput]

theorem dualizeLeftOutput_kernel (x y : bordisms.Hom X (disjointUnion.obj A C)) :
    (bordisms.homKernel partitionFunction X (disjointUnion.obj A C)).value x y =
      (bordisms.homKernel partitionFunction (L.inputWithLeftDual X A) C).value (L.dualizeLeftOutput X A C x)
        (L.dualizeLeftOutput X A C y) := by
  rw [bordisms.homKernel_value, bordisms.homKernel_value, L.tracePairing_dualizeLeftOutput]

/-- The induced unitary on 𝒞_BU^HS, leaving A outgoing. -/
def rightOutputUnitary (X A C : Obj) : bordisms.HSHom partitionFunction X (disjointUnion.obj A C) ≃ₗᵢ[ℂ]
    bordisms.HSHom partitionFunction (L.inputWithRightDual X C) A :=
  (bordisms.homKernel partitionFunction X (disjointUnion.obj A C)).relabelUnitary (bordisms.homKernel
    partitionFunction (L.inputWithRightDual X C) A)
    (L.dualizeRightOutput X A C) (L.dualizeRightOutput X A C).surjective (L.dualizeRightOutput_kernel
      partitionFunction)

/-- The induced unitary on 𝒞_BU^HS, leaving C outgoing. -/
def leftOutputUnitary (X A C : Obj) : bordisms.HSHom partitionFunction X (disjointUnion.obj A C) ≃ₗᵢ[ℂ]
    bordisms.HSHom partitionFunction (L.inputWithLeftDual X A) C :=
  (bordisms.homKernel partitionFunction X (disjointUnion.obj A C)).relabelUnitary (bordisms.homKernel
    partitionFunction (L.inputWithLeftDual X A) C)
    (L.dualizeLeftOutput X A C) (L.dualizeLeftOutput X A C).surjective (L.dualizeLeftOutput_kernel
      partitionFunction)

@[simp] theorem rightOutputUnitary_ket (x : bordisms.Hom X (disjointUnion.obj A C)) :
    L.rightOutputUnitary partitionFunction X A C ∣x⟩ = ∣L.dualizeRightOutput X A C x⟩ :=
  (bordisms.homKernel partitionFunction X (disjointUnion.obj A C)).relabelUnitary_ket (bordisms.homKernel
    partitionFunction (L.inputWithRightDual X C) A)
    (L.dualizeRightOutput X A C) (L.dualizeRightOutput X A C).surjective (L.dualizeRightOutput_kernel
      partitionFunction) x

@[simp] theorem leftOutputUnitary_ket (x : bordisms.Hom X (disjointUnion.obj A C)) :
    L.leftOutputUnitary partitionFunction X A C ∣x⟩ = ∣L.dualizeLeftOutput X A C x⟩ :=
  (bordisms.homKernel partitionFunction X (disjointUnion.obj A C)).relabelUnitary_ket (bordisms.homKernel
    partitionFunction (L.inputWithLeftDual X A) C)
    (L.dualizeLeftOutput X A C) (L.dualizeLeftOutput X A C).surjective (L.dualizeLeftOutput_kernel
      partitionFunction) x

@[simp] theorem rightOutputUnitary_symm_ket (y : bordisms.Hom (L.inputWithRightDual X C) A) :
    (L.rightOutputUnitary partitionFunction X A C).symm ∣y⟩ = ∣(L.dualizeRightOutput X A C).symm y⟩ := by
  rw [LinearIsometryEquiv.symm_apply_eq, L.rightOutputUnitary_ket, Equiv.apply_symm_apply]

@[simp] theorem leftOutputUnitary_symm_ket (y : bordisms.Hom (L.inputWithLeftDual X A) C) :
    (L.leftOutputUnitary partitionFunction X A C).symm ∣y⟩ = ∣(L.dualizeLeftOutput X A C).symm y⟩ := by
  rw [LinearIsometryEquiv.symm_apply_eq, L.leftOutputUnitary_ket, Equiv.apply_symm_apply]

end PartialComposition
end Wormholes.TracePairingData.TensorData
