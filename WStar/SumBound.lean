module

public import WStar.SumPair
public import WStar.Squaring

/-!
# Uniform bounds on finite rectangles

On a fixed finite square, summing the entry bounds gives a constant
depending on the cardinality. The C*-identity removes that constant
by iterated squaring. The resulting bound applies to all rectangles,
even when the original category has no finite sums.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped WStar.HomNorm

namespace WStar.IsOrthogonalSum

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  {ι : Type*} {X : ι → C} {S : C} {u : ∀ i, X i ⟶ S} (hu : IsOrthogonalSum u)

include hu in
theorem norm_inclusion_le (i : ι) : ‖u i‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [← CStarCategory.norm_self_comp_dagger, hu.isometry, one_pow]
  exact CStarCategory.norm_id_le_one _

theorem norm_sandwich_le {A B D E : C} {a : A ⟶ B} {b : D ⟶ E}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (f : B ⟶ D) : ‖a ≫ f ≫ b‖ ≤ ‖f‖ := by
  refine (CStarCategory.norm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) ha).trans ?_
  exact (CStarCategory.norm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb)

include hu in
theorem partial_square_le {T : C} (f : T ⟶ S) (t : Finset ι) :
    ‖f ≫ partialRange u t ≫ dagger f‖ ≤ ‖f‖ ^ 2 := by
  rw [sq]
  refine (CStarCategory.norm_comp_le _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (CStarCategory.norm_comp_le _ _).trans ?_
  rw [CStarCategory.norm_dagger]
  exact mul_le_of_le_one_left (norm_nonneg _) (hu.partial_norm_le t)

end WStar.IsOrthogonalSum

namespace WStar.SumPair

open IsOrthogonalSum

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive A] [Linear ℂ A] [Preadditive C] [Linear ℂ C] [Preadditive D] [Linear ℂ D]
  [DaggerCategory A] [DaggerCategory C] [DaggerCategory D]
  [DaggerPreadditive A] [DaggerLinear ℂ A] [∀ X Y : A, Norm (X ⟶ Y)] [CStarCategory A]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [DaggerPreadditive D] [DaggerLinear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D]
  {I : A ⥤ C} [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ] [I.PreservesDagger]
  {F : A ⥤ D} [F.Additive] [F.Linear ℂ] [F.PreservesDagger]
  (R S : SumPair.{w} I F)

theorem norm_coeff_le (f : R.src ⟶ S.src) (i : R.Index) (j : S.Index) :
    ‖R.coeff S f i j‖ ≤ ‖f‖ := by
  let a := I.preimage (X := R.label i) (Y := S.label j) (entry R.sourceInclusion S.sourceInclusion f i j)
  change ‖F.map a‖ ≤ _
  refine (F.norm_map_le a).trans ?_
  rw [← I.norm_map a]
  dsimp only [a]
  rw [I.map_preimage]
  exact norm_sandwich_le (R.hu.norm_inclusion_le i)
    ((CStarCategory.norm_dagger _).trans_le (S.hu.norm_inclusion_le j)) _

private theorem coarse (s : Finset R.Index) (f : R.src ⟶ R.src) :
    ‖finiteMatrix R.targetInclusion R.targetInclusion (R.coeff R f) s s‖ ≤ ((s.card : ℝ) * s.card) * ‖f‖ := by
  rw [finiteMatrix]
  have h (i j : R.Index) : ‖dagger (R.targetInclusion i) ≫ R.coeff R f i j ≫ R.targetInclusion j‖ ≤ ‖f‖ :=
    (norm_sandwich_le ((CStarCategory.norm_dagger _).trans_le (R.hv.norm_inclusion_le i))
      (R.hv.norm_inclusion_le j) _).trans (R.norm_coeff_le R f i j)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ s, ∑ _j ∈ s, ‖f‖ :=
      Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => h i j)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, mul_assoc]

private theorem square (s : Finset R.Index) (f : R.src ⟶ R.src) :
    ‖finiteMatrix R.targetInclusion R.targetInclusion (R.coeff R f) s s‖ ≤ ‖f‖ := by
  refine contractive_of_squaring (fun z : R.src ⟶ R.src => ‖z‖)
    (fun z => ‖finiteMatrix R.targetInclusion R.targetInclusion (R.coeff R z) s s‖) norm_nonneg
    (K := s.card * (s.card : ℝ)) (by positivity) (R.coarse s) ?_ f
  intro z
  refine ⟨_, R.hu.partial_square_le z s, ?_⟩
  rw [← CStarCategory.norm_self_comp_dagger, R.finite_comp_dagger]

theorem norm_rectangle_le (f : R.src ⟶ S.src) (s : Finset R.Index) (t : Finset S.Index) :
    ‖finiteMatrix R.targetInclusion S.targetInclusion (R.coeff S f) s t‖ ≤ ‖f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← CStarCategory.norm_self_comp_dagger, R.finite_comp_dagger]
  exact (R.square s _).trans (S.hu.partial_square_le f t)

end WStar.SumPair
