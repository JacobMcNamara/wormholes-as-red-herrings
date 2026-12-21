module

public import Mathlib

/-!
# Algebraic commutants for a family of Hilbert spaces

The commutant consists of objectwise bounded operators intertwining every
arrow in a specified family. Bicommutant arrows intertwine all these
operator families. They contain the original arrows, are closed under
identity, composition, and complex linear combinations, and are closed in
both the operator-norm and weak operator topologies.
For a dagger-closed input family, the bicommutant is dagger closed too.

The triple-commutant identity is purely algebraic. None of these statements
identifies the bicommutant with the strong or weak closure of the original
arrows, constructs a W*-category predual, or proves a bicommutant theorem.
The object set and Hilbert-space dimensions are unrestricted. Operator
families are not required to have a uniform bound across all objects.
-/

@[expose] public noncomputable section

namespace Wormholes
namespace OperatorCommutant

universe u v

variable {Obj : Type u} (H : Obj → Type v)
  [∀ A, NormedAddCommGroup (H A)] [∀ A, InnerProductSpace ℂ (H A)]

/-- A bounded endomorphism at each object, without a uniform norm bound. -/
abbrev Family := ∀ A, H A →L[ℂ] H A

/-- The input sets of bounded arrows between the chosen Hilbert spaces. -/
abbrev Arrows := ∀ A B, Set (H A →L[ℂ] H B)

variable {H}

/-- Families intertwining every given arrow form a complex-linear subspace
of the product of all objectwise bounded-operator spaces. -/
def commutant (R : Arrows H) : Submodule ℂ (Family H) where
  carrier := {T | ∀ A B (f : H A →L[ℂ] H B), f ∈ R A B →
    (T B).comp f = f.comp (T A)}
  zero_mem' := by simp
  add_mem' := by
    intro S T hS hT A B f hf
    simpa only [Pi.add_apply, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add] using congrArg₂ (· + ·) (hS A B f hf) (hT A B f hf)
  smul_mem' := by
    intro c T hT A B f hf
    simpa only [Pi.smul_apply, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul] using congrArg (c • ·) (hT A B f hf)

@[simp]
theorem mem_commutant (R : Arrows H) (T : Family H) :
    T ∈ commutant R ↔ ∀ A B (f : H A →L[ℂ] H B), f ∈ R A B →
      (T B).comp f = f.comp (T A) := Iff.rfl

/-- Bicommutant arrows between a fixed pair of objects form a complex-linear
subspace of all bounded operators between those objects. -/
def bicommutant (R : Arrows H) (A B : Obj) : Submodule ℂ (H A →L[ℂ] H B) where
  carrier := {f | ∀ T ∈ commutant R, (T B).comp f = f.comp (T A)}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg T hT
    simpa only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp] using
      congrArg₂ (· + ·) (hf T hT) (hg T hT)
  smul_mem' := by
    intro c f hf T hT
    simpa only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp] using
      congrArg (c • ·) (hf T hT)

@[simp]
theorem mem_bicommutant (R : Arrows H) (A B : Obj) (f : H A →L[ℂ] H B) :
    f ∈ bicommutant R A B ↔
      ∀ T ∈ commutant R, (T B).comp f = f.comp (T A) := Iff.rfl

/-- Regard all the bicommutant subspaces as a new arrow family. -/
def bicommutantArrows (R : Arrows H) : Arrows H :=
  fun A B => bicommutant R A B

/-- Every original arrow belongs to the bicommutant. -/
theorem subset_bicommutant (R : Arrows H) (A B : Obj) :
    R A B ⊆ bicommutant R A B := by
  intro f hf T hT
  exact hT A B f hf

/-- Each identity arrow intertwines every operator family. -/
theorem id_mem_bicommutant (R : Arrows H) (A : Obj) :
    ContinuousLinearMap.id ℂ (H A) ∈ bicommutant R A A := by
  intro T hT
  simp

/-- Bicommutant arrows are closed under composition. -/
theorem comp_mem_bicommutant (R : Arrows H) {A B C : Obj}
    {f : H A →L[ℂ] H B} {g : H B →L[ℂ] H C}
    (hf : f ∈ bicommutant R A B) (hg : g ∈ bicommutant R B C) :
    g.comp f ∈ bicommutant R A C := by
  intro T hT
  rw [← ContinuousLinearMap.comp_assoc, hg T hT, ContinuousLinearMap.comp_assoc,
    hf T hT, ← ContinuousLinearMap.comp_assoc]

/-- The identity operator family lies in the commutant. -/
theorem id_mem_commutant (R : Arrows H) :
    (fun A => ContinuousLinearMap.id ℂ (H A)) ∈ commutant R := by
  intro A B f hf
  simp

/-- The commutant is closed under objectwise composition. -/
theorem comp_mem_commutant (R : Arrows H) {S T : Family H}
    (hS : S ∈ commutant R) (hT : T ∈ commutant R) :
    (fun A => (S A).comp (T A)) ∈ commutant R := by
  intro A B f hf
  rw [ContinuousLinearMap.comp_assoc, hT A B f hf, ← ContinuousLinearMap.comp_assoc,
    hS A B f hf, ContinuousLinearMap.comp_assoc]

/-- Bicommutant arrow spaces are closed in the operator-norm topology. -/
theorem isClosed_bicommutant (R : Arrows H) (A B : Obj) :
    IsClosed (bicommutant R A B : Set (H A →L[ℂ] H B)) := by
  change IsClosed {f | ∀ T ∈ commutant R, (T B).comp f = f.comp (T A)}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun T => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const.clm_comp continuous_id)
      (continuous_id.clm_comp continuous_const)

/-- Bicommutant arrow spaces are also weak-operator closed, because
composition by a fixed bounded operator is separately WOT-continuous. This
does not say that they equal the weak closure of the original arrow family. -/
theorem isClosed_bicommutant_wot (R : Arrows H) (A B : Obj) :
    IsClosed {f : H A →WOT[ℂ] H B | f.toCLM ∈ bicommutant R A B} := by
  change IsClosed {f : H A →WOT[ℂ] H B | ∀ T ∈ commutant R,
    ((ContinuousLinearMapWOT.ofCLM (T B)).comp f).toCLM =
      (f.comp (ContinuousLinearMapWOT.ofCLM (T A))).toCLM}
  simp only [ContinuousLinearMapWOT.toCLM_injective.eq_iff, Set.ofPred_forall]
  exact isClosed_iInter fun T => isClosed_iInter fun _ =>
    isClosed_eq (ContinuousLinearMapWOT.continuous_postcomp _)
      (ContinuousLinearMapWOT.continuous_precomp _)

/-- The commutant is closed for the product of the objectwise operator-norm
topologies. This does not impose a uniform norm bound on families. -/
theorem isClosed_commutant (R : Arrows H) :
    IsClosed (commutant R : Set (Family H)) := by
  change IsClosed {T : Family H | ∀ A B (f : H A →L[ℂ] H B), f ∈ R A B →
    (T B).comp f = f.comp (T A)}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun A => isClosed_iInter fun B =>
    isClosed_iInter fun f => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply B).clm_comp continuous_const)
        (continuous_const.clm_comp (continuous_apply A))

/-- The triple-commutant identity is a direct consequence of the definitions.
It does not use an operator-topology bicommutant theorem. -/
theorem commutant_bicommutant (R : Arrows H) :
    commutant (bicommutantArrows R) = commutant R := by
  apply Submodule.ext
  intro T
  constructor
  · intro hT A B f hf
    exact hT A B f (subset_bicommutant R A B hf)
  · intro hT A B f hf
    exact hf T hT

/-- Taking the bicommutant twice has the same arrow spaces as taking it once. -/
theorem bicommutant_idempotent (R : Arrows H) (A B : Obj) :
    bicommutant (bicommutantArrows R) A B = bicommutant R A B := by
  ext f
  simp only [mem_bicommutant, commutant_bicommutant]

section Adjoint

variable [∀ A, CompleteSpace (H A)]

/-- Dagger closure of the input arrows. This is a genuine input hypothesis. -/
def IsDaggerClosed (R : Arrows H) : Prop :=
  ∀ A B (f : H A →L[ℂ] H B), f ∈ R A B →
    ContinuousLinearMap.adjoint f ∈ R B A

/-- The commutant of a dagger-closed family is closed under objectwise adjoints. -/
theorem adjoint_mem_commutant (R : Arrows H) (hR : IsDaggerClosed R)
    {T : Family H} (hT : T ∈ commutant R) :
    (fun A => ContinuousLinearMap.adjoint (T A)) ∈ commutant R := by
  intro A B f hf
  have h := congrArg ContinuousLinearMap.adjoint
    (hT B A (ContinuousLinearMap.adjoint f) (hR A B f hf))
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    using h.symm

/-- The bicommutant of a dagger-closed family is closed under adjoints. -/
theorem adjoint_mem_bicommutant (R : Arrows H) (hR : IsDaggerClosed R)
    {A B : Obj} {f : H A →L[ℂ] H B} (hf : f ∈ bicommutant R A B) :
    ContinuousLinearMap.adjoint f ∈ bicommutant R B A := by
  intro T hT
  have h := congrArg ContinuousLinearMap.adjoint
    (hf (fun A => ContinuousLinearMap.adjoint (T A)) (adjoint_mem_commutant R hR hT))
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    using h.symm

end Adjoint
end OperatorCommutant
end Wormholes
