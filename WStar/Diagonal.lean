module

public import WStar.NormalSum
public import WStar.SumBound

/-!
# Direct sums of uniformly bounded families of arrows

The finite diagonal operators obey the supremum bound by iterated
squaring. A weak-star cluster point of these partial sums is the
unique arrow with the given components.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Filter
open scoped WStar.HomNorm

namespace WStar.IsOrthogonalSum

variable {C : Type*} [Category* C] [Preadditive C] [DaggerCategory C]
  {ι : Type*} {X Y Z : ι → C} {S T U : C}
  {u : ∀ i, X i ⟶ S} {v : ∀ i, Y i ⟶ T} {w : ∀ i, Z i ⟶ U}
  (hu : IsOrthogonalSum u) (hv : IsOrthogonalSum v)

def diagonal (u : ∀ i, X i ⟶ S) (v : ∀ i, Y i ⟶ T)
    (a : ∀ i, X i ⟶ Y i) (s : Finset ι) : S ⟶ T :=
  ∑ i ∈ s, dagger (u i) ≫ a i ≫ v i

include hu in
theorem inclusion_diagonal (a : ∀ i, X i ⟶ Y i) {i : ι} {s : Finset ι} (hi : i ∈ s) :
    u i ≫ diagonal u v a s = a i ≫ v i := by
  classical
  rw [diagonal, Preadditive.comp_sum, Finset.sum_eq_single_of_mem i hi,
    ← Category.assoc, hu.isometry, Category.id_comp]
  intro j _ hj
  rw [← Category.assoc, hu.orthogonal hj.symm, Limits.zero_comp]

include hv in
theorem diagonal_comp (a : ∀ i, X i ⟶ Y i) (b : ∀ i, Y i ⟶ Z i) (s : Finset ι) :
    diagonal u v a s ≫ diagonal v w b s = diagonal u w (fun i => a i ≫ b i) s := by
  rw [diagonal, Preadditive.sum_comp]
  change _ = ∑ i ∈ s, dagger (u i) ≫ (a i ≫ b i) ≫ w i
  apply Finset.sum_congr rfl
  intro i hi
  rw [Category.assoc, Category.assoc, hv.inclusion_diagonal b hi, Category.assoc (a i)]

variable [DaggerPreadditive C]

theorem dagger_diagonal (a : ∀ i, X i ⟶ Y i) (s : Finset ι) :
    dagger (diagonal u v a s) = diagonal v u (fun i => dagger (a i)) s := by
  simp only [diagonal, dagger_sum, dagger_comp, dagger_dagger, Category.assoc]

variable [Linear ℂ C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]

include hu in
private theorem diagonal_square_bound (a : ∀ i, X i ⟶ X i) (s : Finset ι)
    {M : ℝ} (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M) :
    ‖diagonal u u a s‖ ≤ M := by
  let B := {p : ℝ × (∀ i, X i ⟶ X i) // 0 ≤ p.1 ∧ ∀ i, ‖p.2 i‖ ≤ p.1}
  refine contractive_of_squaring (fun p : B => p.val.1)
    (fun p => ‖diagonal u u p.val.2 s‖) (fun p => p.property.1)
    (K := s.card) (by positivity) ?_ ?_ ⟨⟨M, a⟩, hM, ha⟩
  · intro p
    rw [diagonal]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ =>
      (norm_sandwich_le ((CStarCategory.norm_dagger _).trans_le (hu.norm_inclusion_le i))
        (hu.norm_inclusion_le i) _).trans (p.property.2 i)
  · intro p
    have h (i) : ‖p.val.2 i ≫ dagger (p.val.2 i)‖ ≤ p.val.1 ^ 2 := by
      rw [CStarCategory.norm_self_comp_dagger]
      exact pow_le_pow_left₀ (norm_nonneg _) (p.property.2 i) _
    refine ⟨⟨⟨p.val.1 ^ 2, fun i => p.val.2 i ≫ dagger (p.val.2 i)⟩, sq_nonneg _, h⟩, le_rfl, ?_⟩
    rw [← CStarCategory.norm_self_comp_dagger, dagger_diagonal, hu.diagonal_comp]

include hu hv in
theorem diagonal_bound (a : ∀ i, X i ⟶ Y i) (s : Finset ι)
    {M : ℝ} (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M) : ‖diagonal u v a s‖ ≤ M := by
  apply le_of_sq_le_sq _ hM
  rw [← CStarCategory.norm_self_comp_dagger, dagger_diagonal, hv.diagonal_comp]
  apply hu.diagonal_square_bound _ _ (sq_nonneg _)
  intro i
  rw [CStarCategory.norm_self_comp_dagger]
  exact pow_le_pow_left₀ (norm_nonneg _) (ha i) _

include hu hv in
theorem exists_diagonal (preduals : Presentation C) (a : ∀ i, X i ⟶ Y i)
    {M : ℝ} (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M) :
    ∃! f : S ⟶ T, ‖f‖ ≤ M ∧ ∀ i, u i ≫ f = a i ≫ v i := by
  classical
  obtain ⟨f, hf, hc⟩ := (preduals.hom S T).cluster (l := atTop) (g := diagonal u v a)
    (Eventually.of_forall fun s => hu.diagonal_bound hv a s hM ha)
  have he (i) : u i ≫ f = a i ≫ v i := by
    apply preduals.weak_injective
    apply isClosed_singleton.mem_of_mapClusterPt ((preduals.precomp (u i)).cluster hc)
    filter_upwards [eventually_finset_mem_atTop i] with s hs
    exact congrArg preduals.weak (hu.inclusion_diagonal a hs)
  exact ⟨f, ⟨hf, he⟩, fun _ hp => hu.hom_ext fun i => (hp.2 i).trans (he i).symm⟩

end WStar.IsOrthogonalSum
