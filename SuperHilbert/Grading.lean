module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.Tactic.Module
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Involution

/-!
# Parity on a complex inner product space

A grading is a complex-linear isometric involution. Its `false` and `true` eigenspaces are the
even and odd parts, with eigenvalues `+1` and `-1`. The corresponding bounded
projections give an orthogonal decomposition of every vector. Both sectors carry the
usual positive norm. Only the adjoint identity requires completeness.
-/

@[expose] public noncomputable section

namespace SuperHilbert

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A grading on a complex inner product space is an isometric linear involution. -/
structure Grading where
  parity : H ≃ₗᵢ[ℂ] H
  involutive : Function.Involutive parity

namespace Grading

variable {H} (grading₁ : Grading H)

/-- `false` is even and `true` is odd; parity has eigenvalue `+1` or `-1`. -/
def Homogeneous (p : Bool) (x : H) : Prop := grading₁.parity x = if p then -x else x

@[simp] theorem homogeneous_false (x : H) : grading₁.Homogeneous false x ↔ grading₁.parity x = x := Iff.rfl
@[simp] theorem homogeneous_true (x : H) : grading₁.Homogeneous true x ↔ grading₁.parity x = -x := Iff.rfl

@[simp]
theorem homogeneous_zero (p : Bool) : grading₁.Homogeneous p 0 := by
  cases p <;> simp [Homogeneous]

theorem Homogeneous.add {p : Bool} {x y : H}
    (hx : grading₁.Homogeneous p x) (hy : grading₁.Homogeneous p y) : grading₁.Homogeneous p (x + y) := by
  cases p <;> simp_all [Homogeneous, map_add, add_comm]

theorem Homogeneous.smul {p : Bool} {x : H}
    (hx : grading₁.Homogeneous p x) (a : ℂ) : grading₁.Homogeneous p (a • x) := by
  cases p <;> simp_all [Homogeneous, map_smul]

/-- The actual homogeneous eigenspace, with the inherited complex-linear structure. -/
def subspace (p : Bool) : Submodule ℂ H where
  carrier := {x | grading₁.Homogeneous p x}
  zero_mem' := grading₁.homogeneous_zero p
  add_mem' := fun hx hy => Homogeneous.add grading₁ hx hy
  smul_mem' := fun a _ hx => Homogeneous.smul grading₁ hx a

@[simp]
theorem mem_subspace (p : Bool) (x : H) : x ∈ grading₁.subspace p ↔ grading₁.Homogeneous p x := Iff.rfl

/-- Identify each parity sector with the corresponding Mathlib eigenspace. -/
theorem subspace_eq_eigenspace (p : Bool) :
    grading₁.subspace p = Module.End.eigenspace grading₁.parity.toLinearEquiv.toLinearMap
      (if p then (-1 : ℂ) else 1) := by
  ext x
  cases p <;> simp

/-- Both parity eigenspaces are closed. -/
theorem isClosed_subspace (p : Bool) : IsClosed (grading₁.subspace p : Set H) := by
  rw [grading₁.subspace_eq_eigenspace]
  exact ContinuousLinearMap.isClosed_eigenspace
    grading₁.parity.toContinuousLinearEquiv.toContinuousLinearMap _

/-- The bounded even and odd projections are the half-sum and half-difference
of the identity and the parity involution. -/
def component (p : Bool) : H →L[ℂ] H :=
  (2 : ℂ)⁻¹ • if p then
    ContinuousLinearMap.id ℂ H - grading₁.parity.toContinuousLinearEquiv.toContinuousLinearMap
  else
    ContinuousLinearMap.id ℂ H + grading₁.parity.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem component_false_apply (x : H) :
    grading₁.component false x = (2 : ℂ)⁻¹ • (x + grading₁.parity x) := rfl

@[simp]
theorem component_true_apply (x : H) :
    grading₁.component true x = (2 : ℂ)⁻¹ • (x - grading₁.parity x) := rfl

/-- Each component lies in the corresponding parity eigenspace. -/
theorem homogeneous_component (p : Bool) (x : H) : grading₁.Homogeneous p (grading₁.component p x) := by
  let σ := grading₁.parity.toContinuousLinearEquiv.toContinuousLinearMap
  rw [← grading₁.mem_subspace, grading₁.subspace_eq_eigenspace]
  cases p
  · have hx := (σ.equivEigenspaceProd grading₁.involutive x).1.property
    erw [σ.coe_equivEigenspaceProd_fst grading₁.involutive] at hx
    exact hx
  · have hx := (σ.equivEigenspaceProd grading₁.involutive x).2.property
    erw [σ.coe_equivEigenspaceProd_snd grading₁.involutive] at hx
    exact hx

/-- Every vector is the sum of its even and odd components. -/
theorem components_sum (x : H) : grading₁.component false x + grading₁.component true x = x := by
  let σ := grading₁.parity.toContinuousLinearEquiv.toContinuousLinearMap
  have hx := (σ.equivEigenspaceProd grading₁.involutive).symm_apply_apply x
  erw [σ.equivEigenspaceProd_symm_apply grading₁.involutive, σ.coe_equivEigenspaceProd_fst grading₁.involutive,
    σ.coe_equivEigenspaceProd_snd grading₁.involutive] at hx
  exact hx

/-- Projection onto the matching parity fixes a homogeneous vector and the
other projection annihilates it. -/
theorem component_of_homogeneous {q : Bool} {x : H} (hx : grading₁.Homogeneous q x) (p : Bool) :
    grading₁.component p x = if p = q then x else 0 := by
  cases p <;> cases q <;> simp only [homogeneous_false, homogeneous_true] at hx <;>
    simp only [component_false_apply, component_true_apply, hx, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte] <;> module

@[simp]
theorem component_component (p q : Bool) (x : H) :
    grading₁.component p (grading₁.component q x) = if p = q then grading₁.component q x else 0 :=
  grading₁.component_of_homogeneous (grading₁.homogeneous_component q x) p

/-- Each parity component is a projection onto its homogeneous subspace. -/
theorem component_isProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (grading₁ : Grading E) (p : Bool) :
    LinearMap.IsProj (grading₁.subspace p) (grading₁.component p).toLinearMap where
  map_mem x := grading₁.homogeneous_component p x
  map_id x hx := by
    change grading₁.component p x = x
    simpa only [↓reduceIte] using grading₁.component_of_homogeneous hx p

/-- Parity acts by the corresponding sign before either component map. -/
theorem component_parity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (grading₁ : Grading E) (p : Bool) (x : E) :
    grading₁.component p (grading₁.parity x) = if p then -(grading₁.component p x) else grading₁.component
      p x := by
  cases p
  · simp only [component_false_apply, Bool.false_eq_true, ↓reduceIte]
    rw [grading₁.involutive x, add_comm]
  · simp only [component_true_apply, ↓reduceIte]
    rw [grading₁.involutive x]
    module

/-- A vector belonging to both parity sectors is zero. -/
theorem eq_zero_of_even_and_odd {x : H}
    (heven : grading₁.Homogeneous false x) (hodd : grading₁.Homogeneous true x) : x = 0 := by
  have h : grading₁.component false x = x := by
    simpa only [↓reduceIte] using grading₁.component_of_homogeneous heven false
  have h' : grading₁.component false x = 0 := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using grading₁.component_of_homogeneous hodd false
  exact h.symm.trans h'

/-- Vectors of opposite parity are orthogonal in the positive Hilbert inner product. -/
theorem inner_eq_zero_of_ne {p q : Bool} {x y : H}
    (hx : grading₁.Homogeneous p x) (hy : grading₁.Homogeneous q y) (hpq : p ≠ q) :
    inner ℂ x y = 0 := by
  have hinner := grading₁.parity.inner_map_map x y
  cases p <;> cases q
  · exact (hpq rfl).elim
  · rw [show grading₁.parity x = x from hx, show grading₁.parity y = -y from hy,
      inner_neg_right] at hinner
    exact neg_eq_self.mp hinner
  · rw [show grading₁.parity x = -x from hx, show grading₁.parity y = y from hy,
      inner_neg_left] at hinner
    exact neg_eq_self.mp hinner
  · exact (hpq rfl).elim

theorem components_orthogonal (x y : H) :
    inner ℂ (grading₁.component false x) (grading₁.component true y) = 0 :=
  grading₁.inner_eq_zero_of_ne (grading₁.homogeneous_component false x) (grading₁.homogeneous_component true y)
    (by decide)

/-- Orthogonality gives the Hilbert norm decomposition. -/
theorem norm_sq_components (x : H) :
    ‖x‖ ^ 2 = ‖grading₁.component false x‖ ^ 2 + ‖grading₁.component true x‖ ^ 2 := by
  conv_lhs => rw [← grading₁.components_sum x]
  simpa only [pow_two] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (grading₁.components_orthogonal x x)

theorem parity_symm : grading₁.parity.symm = grading₁.parity := by
  apply LinearIsometryEquiv.ext
  intro x
  apply grading₁.parity.injective
  rw [LinearIsometryEquiv.apply_symm_apply, grading₁.involutive]

/-- In a complete Hilbert space the parity involution is self-adjoint. -/
theorem parity_adjoint [CompleteSpace H] :
    (grading₁.parity.toContinuousLinearEquiv.toContinuousLinearMap).adjoint =
      grading₁.parity.toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [LinearIsometryEquiv.adjoint_eq_symm, grading₁.parity_symm]

/-- A linear map is determined by its values on the two homogeneous sectors. -/
theorem linearMap_ext_of_homogeneous {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T U : H →ₗ[ℂ] V)
    (h : ∀ p x, grading₁.Homogeneous p x → T x = U x) : T = U := by
  apply LinearMap.ext
  intro x
  rw [← grading₁.components_sum x, map_add, map_add,
    h false _ (grading₁.homogeneous_component false x), h true _ (grading₁.homogeneous_component true x)]

/-- A complex bilinear map is determined by its values on homogeneous pairs. -/
theorem bilinearMap_ext_of_homogeneous {K V : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [AddCommGroup V] [Module ℂ V]
    (grading₂ : Grading K) (T U : H →ₗ[ℂ] K →ₗ[ℂ] V)
    (h : ∀ p q x y, grading₁.Homogeneous p x → grading₂.Homogeneous q y → T x y = U x y) : T = U := by
  apply grading₁.linearMap_ext_of_homogeneous T U
  intro p x hx
  apply grading₂.linearMap_ext_of_homogeneous
  intro q y hy
  exact h p q x y hx hy

/-- The same uniqueness principle applies to bounded bilinear maps. -/
theorem continuousBilinearMap_ext_of_homogeneous {K V : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (grading₂ : Grading K) (T U : H →L[ℂ] K →L[ℂ] V)
    (h : ∀ p q x y, grading₁.Homogeneous p x → grading₂.Homogeneous q y → T x y = U x y) : T = U := by
  apply ContinuousLinearMap.coe_injective
  apply grading₁.linearMap_ext_of_homogeneous
  intro p x hx
  apply ContinuousLinearMap.coe_injective
  apply grading₂.linearMap_ext_of_homogeneous
  intro q y hy
  exact h p q x y hx hy

end Grading

end SuperHilbert
