module

public import Wormholes.DoubleCommutant
public import Wormholes.DaggerProduct

/-!
# Modular conjugation in the two-sided regular representation

The dagger in 𝒞_BU^HS exchanges the commutant of the left actions
of bordisms with the double commutant. We work with uniformly
bounded families of operators on the Hilbert spaces ⟨⟨A | B⟩⟩.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C E : Obj}
  (partitionFunction : PartitionFunction reflection)

/-- Conjugating a right family by the antiunitary dagger exchanges the
incoming and outgoing roles of the auxiliary boundary. -/
def modularR (rightFamily : bordisms.RightFamily partitionFunction A B) : bordisms.LeftFamily partitionFunction
    B A :=
  fun C =>
    (bordisms.dagger partitionFunction (A := A) (B := C)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((rightFamily C).comp
        (bordisms.dagger partitionFunction (A := C) (B := B)).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Conjugation in the other direction. -/
def modularL (leftFamily : bordisms.LeftFamily partitionFunction C E) : bordisms.RightFamily partitionFunction
    E C :=
  fun A =>
    (bordisms.dagger partitionFunction (A := A) (B := E)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((leftFamily A).comp
        (bordisms.dagger partitionFunction (A := C) (B := A)).toContinuousLinearEquiv.toContinuousLinearMap)

theorem modularR_apply (rightFamily : bordisms.RightFamily partitionFunction A B) (C : Obj)
    (x : bordisms.HSHom partitionFunction C B) :
    modularR partitionFunction rightFamily C x = bordisms.dagger partitionFunction (rightFamily C
      (bordisms.dagger partitionFunction x)) := rfl

theorem modularL_apply (leftFamily : bordisms.LeftFamily partitionFunction C E) (A : Obj)
    (x : bordisms.HSHom partitionFunction C A) :
    modularL partitionFunction leftFamily A x = bordisms.dagger partitionFunction (leftFamily A
      (bordisms.dagger partitionFunction x)) := rfl

@[simp] theorem modularL_modularR (rightFamily : bordisms.RightFamily partitionFunction A B) :
    modularL partitionFunction (modularR partitionFunction rightFamily) = rightFamily := by
  funext C
  ext x
  rw [modularL_apply, modularR_apply, bordisms.dagger_invol, bordisms.dagger_invol]

@[simp] theorem modularR_modularL (leftFamily : bordisms.LeftFamily partitionFunction C E) :
    modularR partitionFunction (modularL partitionFunction leftFamily) = leftFamily := by
  funext A
  ext x
  rw [modularR_apply, modularL_apply, bordisms.dagger_invol, bordisms.dagger_invol]

theorem modularR_norm_le (rightFamily : bordisms.RightFamily partitionFunction A B) (C : Obj) :
    ‖modularR partitionFunction rightFamily C‖ ≤ ‖rightFamily C‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [modularR_apply, LinearIsometryEquiv.norm_map]
  simpa using (rightFamily C).le_opNorm (bordisms.dagger partitionFunction x)

theorem modularL_norm_le (leftFamily : bordisms.LeftFamily partitionFunction C E) (A : Obj) :
    ‖modularL partitionFunction leftFamily A‖ ≤ ‖leftFamily A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [modularL_apply, LinearIsometryEquiv.norm_map]
  simpa using (leftFamily A).le_opNorm (bordisms.dagger partitionFunction x)

@[simp] theorem modularR_norm (rightFamily : bordisms.RightFamily partitionFunction A B) (C : Obj) :
    ‖modularR partitionFunction rightFamily C‖ = ‖rightFamily C‖ := by
  apply le_antisymm (modularR_norm_le partitionFunction rightFamily C)
  simpa only [modularL_modularR] using modularL_norm_le partitionFunction (modularR partitionFunction
    rightFamily) C

@[simp] theorem modularL_norm (leftFamily : bordisms.LeftFamily partitionFunction C E) (A : Obj) :
    ‖modularL partitionFunction leftFamily A‖ = ‖leftFamily A‖ := by
  apply le_antisymm (modularL_norm_le partitionFunction leftFamily A)
  simpa only [modularR_modularL] using modularR_norm_le partitionFunction (modularL partitionFunction
    leftFamily) A

theorem modular_commutes (leftFamily : bordisms.LeftFamily partitionFunction C E) (rightFamily :
    bordisms.RightFamily partitionFunction A B)
    (h : Commutes leftFamily rightFamily) : Commutes (modularR partitionFunction rightFamily)
      (modularL partitionFunction leftFamily) := by
  intro x
  rw [modularR_apply, modularL_apply, modularL_apply, modularR_apply,
    bordisms.dagger_invol, bordisms.dagger_invol, h]

theorem modular_commutes_iff (leftFamily : bordisms.LeftFamily partitionFunction C E) (rightFamily :
    bordisms.RightFamily partitionFunction A B) :
    Commutes (modularR partitionFunction rightFamily) (modularL partitionFunction leftFamily) ↔
      Commutes leftFamily rightFamily := by
  refine ⟨fun h => ?_, modular_commutes partitionFunction leftFamily rightFamily⟩
  simpa only [modularR_modularL, modularL_modularR] using
    modular_commutes partitionFunction (modularR partitionFunction rightFamily)
      (modularL partitionFunction leftFamily) h

variable (traceFolds : bordisms.TraceFolds)

@[simp] theorem modularL_regularL (g : bordisms.HSHom partitionFunction B C) :
    modularL partitionFunction (regularL partitionFunction traceFolds g) =
      regularR partitionFunction traceFolds (bordisms.dagger partitionFunction g) := by
  funext A
  exact dagger_conjugate_left partitionFunction traceFolds A g

@[simp] theorem modularR_regularR (f : bordisms.HSHom partitionFunction A B) :
    modularR partitionFunction (regularR partitionFunction traceFolds f) =
      regularL partitionFunction traceFolds (bordisms.dagger partitionFunction f) := by
  funext C
  exact dagger_conjugate_right partitionFunction traceFolds C f

/-- Geometric commutation and uniform boundedness are equivalent, after
conjugation, to right-linearity on every completed arrow and the same bound. -/
theorem inCommutant_iff_modularR_rightLinear (rightFamily : bordisms.RightFamily partitionFunction A B) :
    InCommutant partitionFunction traceFolds rightFamily ↔
      (∃ M : ℝ, ∀ C, ‖modularR partitionFunction rightFamily C‖ ≤ M) ∧ RightLinear partitionFunction traceFolds
        (modularR partitionFunction rightFamily) := by
  simp only [modularR_norm]
  constructor
  · intro hU
    refine ⟨hU.1, ?_⟩
    intro C E f
    have h := modular_commutes partitionFunction (regularL partitionFunction traceFolds (bordisms.dagger
      partitionFunction f)) rightFamily
      ((regularL_inBicommutant partitionFunction traceFolds (bordisms.dagger partitionFunction f)).2
        rightFamily hU)
    rwa [modularL_regularL, bordisms.dagger_invol] at h
  · rintro ⟨hb, hlin⟩
    refine ⟨hb, ?_⟩
    intro C E g
    apply (modular_commutes_iff partitionFunction _ rightFamily).mp
    rw [modularL_regularL]
    exact hlin _

variable (cylinders : bordisms.CylinderSemigroup)

include cylinders in
/-- In the two-sided regular representation, modular conjugation carries
the commutant onto the double commutant. -/
theorem inCommutant_iff_modularR_inBicommutant (rightFamily : bordisms.RightFamily partitionFunction A B) :
    InCommutant partitionFunction traceFolds rightFamily ↔ InBicommutant partitionFunction traceFolds
      (modularR partitionFunction rightFamily) := by
  rw [inBicommutant_iff partitionFunction traceFolds cylinders, inCommutant_iff_modularR_rightLinear
    partitionFunction traceFolds rightFamily]

include cylinders in
theorem inBicommutant_iff_modularL_inCommutant (leftFamily : bordisms.LeftFamily partitionFunction C E) :
    InBicommutant partitionFunction traceFolds leftFamily ↔ InCommutant partitionFunction traceFolds
      (modularL partitionFunction leftFamily) := by
  rw [inCommutant_iff_modularR_inBicommutant partitionFunction traceFolds cylinders, modularR_modularL]

/-- The correspondence as an equivalence of the two subtypes of bounded
operator families. Each coordinate preserves the operator norm. -/
def modularEquiv (cylinders : bordisms.CylinderSemigroup) (A B : Obj) :
    {rightFamily : bordisms.RightFamily partitionFunction A B // InCommutant partitionFunction traceFolds
      rightFamily} ≃
      {leftFamily : bordisms.LeftFamily partitionFunction B A // InBicommutant partitionFunction traceFolds
        leftFamily} where
  toFun rightFamily := ⟨modularR partitionFunction rightFamily.val,
    (inCommutant_iff_modularR_inBicommutant partitionFunction traceFolds cylinders rightFamily.val).mp
    rightFamily.property⟩
  invFun leftFamily := ⟨modularL partitionFunction leftFamily.val,
    (inBicommutant_iff_modularL_inCommutant partitionFunction traceFolds cylinders leftFamily.val).mp
    leftFamily.property⟩
  left_inv rightFamily := Subtype.ext (modularL_modularR partitionFunction rightFamily.val)
  right_inv leftFamily := Subtype.ext (modularR_modularL partitionFunction leftFamily.val)

end Wormholes.TracePairingData
