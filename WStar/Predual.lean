module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Matrix coefficients of uniformly bounded operator families

The candidate predual is the norm-closed span of matrix coefficients in the
continuous dual of a subspace of the bounded operator families. Riesz
representation reconstructs a uniformly bounded family from its bidual data.
-/

@[expose] public noncomputable section

namespace WStar.OperatorPredual

open InnerProductSpace
open scoped ENNReal

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {I : Type*} (H K : I → Type*)
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]

abbrev Family := lp (fun i => H i →L[ℂ] K i) ∞

variable {H K} (E : Submodule ℂ (Family H K))

/-- Evaluation of one matrix coefficient, restricted to the given subspace. -/
def coefficient (i : I) (x : H i) (y : K i) : StrongDual ℂ E :=
  ({ toFun := fun T => inner ℂ y (T.val i x)
     map_add' := by intros; simp [inner_add_right]
     map_smul' := by intros; simp [inner_smul_right] } : E →ₗ[ℂ] ℂ).mkContinuous
    (‖x‖ * ‖y‖) (by
      intro T
      calc
        ‖inner ℂ y (T.val i x)‖ ≤ ‖y‖ * ‖T.val i x‖ := norm_inner_le_norm _ _
        _ ≤ ‖y‖ * (‖T.val i‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((T.val i).le_opNorm x) (norm_nonneg y)
        _ ≤ ‖y‖ * (‖T.val‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero T.val i)
              (norm_nonneg x)) (norm_nonneg y)
        _ = (‖x‖ * ‖y‖) * ‖T‖ := by rw [Submodule.norm_coe]; ring)

@[simp] theorem coefficient_apply (i : I) (x : H i) (y : K i) (T : E) :
    coefficient E i x y T = inner ℂ y (T.val i x) := rfl

theorem coefficient_norm_le (i : I) (x : H i) (y : K i) :
    ‖coefficient E i x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold coefficient
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

local instance dualNormed : NormedAddCommGroup (StrongDual ℂ E) := inferInstance

/-- The candidate predual, with its inherited norm. -/
def space : Submodule ℂ (StrongDual ℂ E) :=
  (Submodule.span ℂ {f | ∃ i x y, f = coefficient E i x y}).topologicalClosure

instance normedSpaceGroup : NormedAddCommGroup ↥(space E) := inferInstance

instance normedSpaceComplex : NormedSpace ℂ ↥(space E) := inferInstance

instance dualSpaceGroup : NormedAddCommGroup (StrongDual ℂ ↥(space E)) := inferInstance

/-- A matrix coefficient viewed as an element of the candidate predual. -/
def matrixCoeff (i : I) (x : H i) (y : K i) : space E :=
  ⟨coefficient E i x y, Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨i, x, y, rfl⟩)⟩

@[simp] theorem matrixCoeff_apply (i : I) (x : H i) (y : K i) (T : E) :
    (matrixCoeff E i x y).val T = inner ℂ y (T.val i x) := rfl

theorem matrixCoeff_norm_le (i : I) (x : H i) (y : K i) :
    ‖matrixCoeff E i x y‖ ≤ ‖x‖ * ‖y‖ := coefficient_norm_le E i x y

@[simp] theorem matrixCoeff_add_left (i : I) (x x' : H i) (y : K i) :
    matrixCoeff E i (x + x') y = matrixCoeff E i x y + matrixCoeff E i x' y := by
  apply Subtype.ext; ext T; simp [inner_add_right]

@[simp] theorem matrixCoeff_smul_left (i : I) (c : ℂ) (x : H i) (y : K i) :
    matrixCoeff E i (c • x) y = c • matrixCoeff E i x y := by
  apply Subtype.ext; ext T; simp [inner_smul_right]

@[simp] theorem matrixCoeff_add_right (i : I) (x : H i) (y y' : K i) :
    matrixCoeff E i x (y + y') = matrixCoeff E i x y + matrixCoeff E i x y' := by
  apply Subtype.ext; ext T; simp [inner_add_left]

@[simp] theorem matrixCoeff_smul_right (i : I) (c : ℂ) (x : H i) (y : K i) :
    matrixCoeff E i x (c • y) = star c • matrixCoeff E i x y := by
  apply Subtype.ext; ext T; simp [inner_smul_left]

/-- Continuous functionals on the candidate predual are determined by their values
on the matrix coefficients. -/
theorem dual_ext {φ ψ : StrongDual ℂ (space E)}
    (h : ∀ i x y, φ (matrixCoeff E i x y) = ψ (matrixCoeff E i x y)) : φ = ψ := by
  let L := (φ - ψ).ker.map (space E).subtype
  have hc : IsClosed (space E : Set (StrongDual ℂ E)) :=
    Submodule.isClosed_topologicalClosure _
  have hL : IsClosed (L : Set (StrongDual ℂ E)) :=
    hc.isClosedMap_subtype_val _ (φ - ψ).isClosed_ker
  have hle : space E ≤ L := by
    apply Submodule.topologicalClosure_minimal _ _ hL
    apply Submodule.span_le.mpr
    rintro _ ⟨i, x, y, rfl⟩
    exact ⟨matrixCoeff E i x y, sub_eq_zero.mpr (h i x y), rfl⟩
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y, hy, hxy⟩ := hle x.property
  have hyx : y = x := Subtype.ext hxy
  subst y
  exact sub_eq_zero.mp hy

variable [∀ i, CompleteSpace (K i)]

def rieszFunctional (φ : StrongDual ℂ (space E)) (i : I) (x : H i) :
    StrongDual ℂ (K i) :=
  ({ toFun := fun y => star (φ (matrixCoeff E i x y))
     map_add' := by intros; simp
     map_smul' := by intros; simp } : K i →ₗ[ℂ] ℂ).mkContinuous
    (‖φ‖ * ‖x‖) (by
      intro y
      change ‖star (φ (matrixCoeff E i x y))‖ ≤ _
      rw [norm_star]
      exact ((φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (matrixCoeff_norm_le E i x y) (norm_nonneg φ))).trans_eq (mul_assoc _ _ _).symm)

def rieszVector (φ : StrongDual ℂ (space E)) (i : I) (x : H i) : K i :=
  (toDual ℂ (K i)).symm (rieszFunctional E φ i x)

theorem rieszVector_inner (φ : StrongDual ℂ (space E)) (i : I)
    (x : H i) (y : K i) :
    inner ℂ y (rieszVector E φ i x) = φ (matrixCoeff E i x y) := by
  unfold rieszVector
  rw [← inner_conj_symm, toDual_symm_apply]
  exact star_star _

theorem rieszVector_norm_le (φ : StrongDual ℂ (space E)) (i : I) (x : H i) :
    ‖rieszVector E φ i x‖ ≤ ‖φ‖ * ‖x‖ := by
  rw [rieszVector, LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  change ‖star (φ (matrixCoeff E i x y))‖ ≤ _
  rw [norm_star]
  exact ((φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (matrixCoeff_norm_le E i x y) (norm_nonneg φ))).trans_eq (mul_assoc _ _ _).symm

/-- Riesz reconstruction at a single coordinate. -/
def operator (φ : StrongDual ℂ (space E)) (i : I) : H i →L[ℂ] K i :=
  ({ toFun := rieszVector E φ i
     map_add' := by
       intro x x'
       apply ext_inner_left ℂ
       intro y
       simp only [inner_add_right, rieszVector_inner, matrixCoeff_add_left, map_add]
     map_smul' := by
       intro c x
       apply ext_inner_left ℂ
       intro y
       simp only [RingHom.id_apply, inner_smul_right, rieszVector_inner,
         matrixCoeff_smul_left, map_smul, smul_eq_mul] } : H i →ₗ[ℂ] K i).mkContinuous
    ‖φ‖ (rieszVector_norm_le E φ i)

@[simp] theorem operator_inner (φ : StrongDual ℂ (space E)) (i : I)
    (x : H i) (y : K i) :
    inner ℂ y (operator E φ i x) = φ (matrixCoeff E i x y) :=
  rieszVector_inner E φ i x y

theorem operator_norm_le (φ : StrongDual ℂ (space E)) (i : I) :
    ‖operator E φ i‖ ≤ ‖φ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (rieszVector_norm_le E φ i)

/-- Every functional on the coefficient predual reconstructs a uniformly bounded family. -/
def reconstruct (φ : StrongDual ℂ (space E)) : Family H K :=
  ⟨operator E φ, memℓp_infty ⟨‖φ‖, by rintro _ ⟨i, rfl⟩; exact operator_norm_le E φ i⟩⟩

@[simp] theorem reconstruct_inner (φ : StrongDual ℂ (space E)) (i : I)
    (x : H i) (y : K i) :
    inner ℂ y (reconstruct E φ i x) = φ (matrixCoeff E i x y) := operator_inner E φ i x y

theorem reconstruct_norm_le (φ : StrongDual ℂ (space E)) :
    ‖reconstruct E φ‖ ≤ ‖φ‖ :=
  lp.norm_le_of_forall_le (norm_nonneg _) (operator_norm_le E φ)

theorem reconstruct_unique (φ : StrongDual ℂ (space E)) (A : Family H K)
    (hA : ∀ i x y, inner ℂ y (A i x) = φ (matrixCoeff E i x y)) :
    A = reconstruct E φ := by
  apply lp.ext
  funext i
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [reconstruct_inner, hA]

/-- Equality of individual matrix coefficients on all original operators is
preserved under reconstruction. -/
theorem reconstruct_coeff_eq (φ : StrongDual ℂ (space E)) (i j : I)
    (x : H i) (y : K i) (z : H j) (v : K j)
    (h : ∀ f : E, inner ℂ y (f.val i x) = inner ℂ v (f.val j z)) :
    inner ℂ y (reconstruct E φ i x) = inner ℂ v (reconstruct E φ j z) := by
  rw [reconstruct_inner, reconstruct_inner]
  exact congrArg φ (Subtype.ext (ContinuousLinearMap.ext h))

/-- A subspace defined by equalities of matrix coefficients contains the
operators reconstructed from its coefficient predual. -/
theorem reconstruct_mem_of_coefficients (φ : StrongDual ℂ (space E))
    (h : ∀ T : Family H K, (∀ (i j : I) (x : H i) (y : K i) (z : H j) (v : K j),
      (∀ f : E, inner ℂ y (f.val i x) = inner ℂ v (f.val j z)) →
        inner ℂ y (T i x) = inner ℂ v (T j z)) → T ∈ E) :
    reconstruct E φ ∈ E :=
  h _ (reconstruct_coeff_eq E φ)

/-- Intertwining relations hold for reconstructed families whenever they hold
for every member of the original space. -/
theorem reconstruct_intertwines (φ : StrongDual ℂ (space E)) {a b : I}
    (U : H b →L[ℂ] H a) (V : K b →L[ℂ] K a)
    (h : ∀ T : E, ∀ x, T.val a (U x) = V (T.val b x)) (x : H b) :
    reconstruct E φ a (U x) = V (reconstruct E φ b x) := by
  apply ext_inner_left ℂ
  intro y
  rw [← V.adjoint_inner_left]
  apply reconstruct_coeff_eq
  intro T
  rw [V.adjoint_inner_left, h]

/-- Evaluation against the coefficient predual. -/
def evaluate (A : E) : StrongDual ℂ (space E) :=
  ({ toFun := fun x => x.val A
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : space E →ₗ[ℂ] ℂ).mkContinuous ‖A‖
    (fun x => (x.val.le_opNorm A).trans_eq (mul_comm _ _))

omit [∀ i, CompleteSpace (K i)] in
@[simp] theorem evaluate_apply (A : E) (x : space E) : evaluate E A x = x.val A := rfl

@[simp] theorem reconstruct_evaluate (A : E) : reconstruct E (evaluate E A) = A.val :=
  (reconstruct_unique E (evaluate E A) A.val (fun _ _ _ => rfl)).symm

@[simp] theorem evaluate_norm (A : E) : ‖evaluate E A‖ = ‖A‖ := by
  apply le_antisymm
  · unfold evaluate
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  · have h := reconstruct_norm_le E (evaluate E A)
    rw [reconstruct_evaluate, Submodule.norm_coe] at h
    exact h

/-- The coefficient predual is a Banach space since it is closed in a continuous dual. -/
instance spaceComplete : CompleteSpace ↥(space E) :=
  (show IsClosed (space E : Set (StrongDual ℂ E)) from
    Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- If the Riesz reconstructed families satisfy the defining relations of the
subspace, evaluation identifies it isometrically with the dual of the predual. -/
def dualEquiv (h : ∀ φ : StrongDual ℂ (space E), reconstruct E φ ∈ E) :
    E ≃ₗᵢ[ℂ] StrongDual ℂ (space E) where
  toFun := evaluate E
  invFun φ := ⟨reconstruct E φ, h φ⟩
  left_inv A := Subtype.ext (reconstruct_evaluate E A)
  right_inv φ := dual_ext E (fun i x y => reconstruct_inner E φ i x y)
  map_add' A B := ContinuousLinearMap.ext (fun x => x.val.map_add A B)
  map_smul' c A := ContinuousLinearMap.ext (fun x => x.val.map_smul c A)
  norm_map' := evaluate_norm E

@[simp] theorem dualEquiv_apply (h : ∀ φ : StrongDual ℂ (space E), reconstruct E φ ∈ E)
    (A : E) (x : space E) : dualEquiv E h A x = x.val A := rfl

@[simp] theorem dualEquiv_symm (h : ∀ φ : StrongDual ℂ (space E), reconstruct E φ ∈ E)
    (φ : StrongDual ℂ (space E)) : ((dualEquiv E h).symm φ).val = reconstruct E φ := rfl

end WStar.OperatorPredual
