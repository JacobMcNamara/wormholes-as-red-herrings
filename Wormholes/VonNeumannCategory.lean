module

public import Wormholes.DoubleCommutant

/-!
# The von Neumann completion 𝒞_BU^vN as a category (§7.3)

An object of `CBUvN` is a spatial manifold B. A morphism
`X ⟶ Y` is a uniformly bounded family of operators (7.23)
commuting with every family (7.20) in the commutant. We use
`vNHom` for the corresponding complex subspace of all families.

The identity is the family of identity operators, including at
objects where the bordism category has no identity. Composition
and the adjoint are defined separately on each ℋ_{B ⊔ Ā}.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C E : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- The objectwise adjoint reverses a right multiplier family. -/
def rightFamilyAdjoint (rightFamily : bordisms.RightFamily partitionFunction A B) :
    bordisms.RightFamily partitionFunction B A :=
  fun C => (rightFamily C).adjoint

/-- The objectwise adjoint reverses a left multiplier family. -/
def leftFamilyAdjoint (leftFamily₂ : bordisms.LeftFamily partitionFunction A B) :
    bordisms.LeftFamily partitionFunction B A :=
  fun C => (leftFamily₂ C).adjoint

/-- Naturality with respect to every geometric left action is preserved by
adjoints. The proof uses dagger closure of those actions, not an assumption
that arbitrary natural transformations are adjoint closed. -/
theorem inCommutant_adjoint {rightFamily : bordisms.RightFamily partitionFunction A B}
    (hU : InCommutant partitionFunction traceFolds rightFamily) :
    InCommutant partitionFunction traceFolds (rightFamilyAdjoint partitionFunction rightFamily) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := hU.1
    refine ⟨M, fun C => ?_⟩
    simpa only [rightFamilyAdjoint, ContinuousLinearMap.adjoint.norm_map] using hM C
  · intro C E f x
    have h : (left partitionFunction traceFolds A (bordisms.dag f)).comp (rightFamily E) =
        (rightFamily C).comp (left partitionFunction traceFolds B (bordisms.dag f)) := by
      ext y
      exact hU.2 (bordisms.dag f) y
    have ha := congrArg ContinuousLinearMap.adjoint h
    have hh : (left partitionFunction traceFolds B f).comp ((rightFamily C).adjoint) =
        ((rightFamily E).adjoint).comp (left partitionFunction traceFolds A f) := by
      simpa only [ContinuousLinearMap.adjoint_comp, left_adjoint, bordisms.invol] using ha.symm
    exact congrArg (fun F => F x) hh

/-- The regular double commutant is closed under objectwise adjoints. -/
theorem inBicommutant_adjoint {leftFamily₂ : bordisms.LeftFamily partitionFunction C E}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₂) :
    InBicommutant partitionFunction traceFolds (leftFamilyAdjoint partitionFunction leftFamily₂) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := hT.1
    refine ⟨M, fun A => ?_⟩
    simpa only [leftFamilyAdjoint, ContinuousLinearMap.adjoint.norm_map] using hM A
  · intro A B U hU x
    have h : (leftFamily₂ B).comp ((U C).adjoint) = ((U E).adjoint).comp (leftFamily₂ A) := by
      ext y
      exact hT.2 (rightFamilyAdjoint partitionFunction U) (inCommutant_adjoint partitionFunction traceFolds hU) y
    have ha := congrArg ContinuousLinearMap.adjoint h
    have hh : ((leftFamily₂ A).adjoint).comp (U E) = (U C).comp ((leftFamily₂ B).adjoint) := by
      simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
        using ha.symm
    exact congrArg (fun F => F x) hh

/-- Zero families are uniformly bounded and commute with all right families. -/
theorem inBicommutant_zero : InBicommutant partitionFunction traceFolds (0 :
    bordisms.LeftFamily partitionFunction A B) := by
  refine ⟨⟨0, fun C => by simp⟩, ?_⟩
  intro C E U hU x
  simp

/-- Adding regular double-commutant arrows adds their uniform bounds. -/
theorem inBicommutant_add {leftFamily₂ leftFamily₁ : bordisms.LeftFamily partitionFunction A B}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₂) (hU : InBicommutant partitionFunction
      traceFolds leftFamily₁) : InBicommutant partitionFunction traceFolds (leftFamily₂ + leftFamily₁) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := hT.1
    obtain ⟨N, hN⟩ := hU.1
    refine ⟨M + N, fun C => ?_⟩
    exact (norm_add_le (leftFamily₂ C) (leftFamily₁ C)).trans (add_le_add (hM C) (hN C))
  · intro C E V hV x
    simpa only [Pi.add_apply, add_apply, map_add] using
      congrArg₂ (· + ·) (hT.2 V hV x) (hU.2 V hV x)

/-- Scalar multiplication scales the common bound by the scalar norm. -/
theorem inBicommutant_smul (c : ℂ) {leftFamily₂ : bordisms.LeftFamily partitionFunction A B}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₂) :
    InBicommutant partitionFunction traceFolds (c • leftFamily₂) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := hT.1
    refine ⟨‖c‖ * M, fun C => ?_⟩
    simpa only [Pi.smul_apply, norm_smul] using
      mul_le_mul_of_nonneg_left (hM C) (norm_nonneg c)
  · intro C E V hV x
    simpa only [Pi.smul_apply, smul_apply, map_smul] using
      congrArg (c • ·) (hT.2 V hV x)

/-- 𝒞_BU^vN(A → B), as a subspace of the families in (7.23). -/
def vNHom (A B : Obj) : Submodule ℂ (bordisms.LeftFamily partitionFunction A B) where
  carrier := {T | InBicommutant partitionFunction traceFolds T}
  zero_mem' := inBicommutant_zero partitionFunction traceFolds
  add_mem' := inBicommutant_add partitionFunction traceFolds
  smul_mem' := inBicommutant_smul partitionFunction traceFolds

@[simp]
theorem mem_vNHom (leftFamily₂ : bordisms.LeftFamily partitionFunction A B) :
    leftFamily₂ ∈ vNHom partitionFunction traceFolds A B ↔ InBicommutant partitionFunction traceFolds
      leftFamily₂ := Iff.rfl

/-- The identity family has uniform operator norm at most one. -/
theorem inBicommutant_id (B : Obj) :
    InBicommutant partitionFunction traceFolds (fun A => ContinuousLinearMap.id ℂ (bordisms.HSHom
      partitionFunction A B)) := by
  refine ⟨⟨1, fun _ => ContinuousLinearMap.norm_id_le⟩, ?_⟩
  intro A C U hU x
  rfl

/-- Composition preserves the regular double commutant; its bound is the
product of the two uniform bounds. -/
theorem inBicommutant_comp {leftFamily₂ : bordisms.LeftFamily partitionFunction A B} {leftFamily₁ :
    bordisms.LeftFamily partitionFunction B C}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₂) (hU : InBicommutant partitionFunction
      traceFolds leftFamily₁) :
    InBicommutant partitionFunction traceFolds (fun E => (leftFamily₁ E).comp (leftFamily₂ E)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := hT.1
    obtain ⟨N, hN⟩ := hU.1
    refine ⟨N * M, fun E => ?_⟩
    exact (ContinuousLinearMap.opNorm_comp_le (leftFamily₁ E) (leftFamily₂ E)).trans
      (mul_le_mul (hN E) (hM E) (norm_nonneg _) ((norm_nonneg (leftFamily₁ E)).trans (hN E)))
  · intro F secondObject V hV x
    change leftFamily₁ F (leftFamily₂ F (V A x)) = V C (leftFamily₁ secondObject (leftFamily₂ secondObject x))
    rw [hT.2 V hV x, hU.2 V hV (leftFamily₂ secondObject x)]

/-- The objects of 𝒞_BU^vN are exactly those of 𝒞_BU^pre. Lean
uses a separate type so that ⟶ denotes morphisms of the completion. -/
structure CBUvN (bordisms : TracePairingData reflection) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) where
  obj : Obj

instance vNCategory : CategoryTheory.Category (CBUvN bordisms partitionFunction traceFolds) where
  Hom X Y := vNHom partitionFunction traceFolds X.obj Y.obj
  id X := ⟨fun A => ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction A X.obj),
    inBicommutant_id partitionFunction traceFolds X.obj⟩
  comp f g := ⟨fun A => (g.val A).comp (f.val A), inBicommutant_comp partitionFunction traceFolds f.property
    g.property⟩
  id_comp f := by
    apply Subtype.ext
    funext A
    ext x
    rfl
  comp_id f := by
    apply Subtype.ext
    funext A
    ext x
    rfl
  assoc f g h := by
    apply Subtype.ext
    funext A
    ext x
    rfl

end Wormholes.TracePairingData
