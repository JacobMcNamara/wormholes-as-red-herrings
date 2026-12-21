module

public import WStar.Matrix
public import TauCeti.CategoryTheory.Dagger.Functor
public import WStar.NormalFunctor

/-!
# Weak-star resolutions of the identity

In a W*-category, the finite partial projections of an orthogonal
sum converge weak-star to the identity. This implies preservation of
arbitrary orthogonal sums by normal linear dagger functors.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Filter
open scoped Topology

namespace WStar.IsOrthogonalSum

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  {ι κ : Type*} {X : ι → C} {Y : κ → C} {S T : C}
  {u : ∀ i, X i ⟶ S} {v : ∀ j, Y j ⟶ T}
  (hu : IsOrthogonalSum u) (hv : IsOrthogonalSum v)

variable (preduals₁ : Presentation C)

include hu in
omit [Linear ℂ C] [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
    [CStarCategory C] in
theorem inclusion_partial {i : ι} {s : Finset ι} (h : i ∈ s) :
    u i ≫ partialRange u s = u i := by
  classical
  rw [partialRange, Preadditive.comp_sum, Finset.sum_eq_single_of_mem i h,
    ← Category.assoc, hu.isometry, Category.id_comp]
  intro j _ hj
  rw [← Category.assoc, hu.orthogonal hj.symm, Limits.zero_comp]

include hu in
theorem tendsto_partialRange :
    Tendsto (fun s => preduals₁.weak (partialRange u s)) atTop (𝓝 (preduals₁.weak (𝟙 S))) := by
  classical
  apply (isCompact_weak_ball (preduals₁.hom S S).eval (preduals₁.hom S S).norm_eval 1)
    |>.tendsto_nhds_of_unique_mapClusterPt
  · refine Eventually.of_forall fun s => ?_
    change ‖(preduals₁.hom S S).weak.symm ((preduals₁.hom S S).weak (partialRange u s))‖ ≤ 1
    rw [LinearEquiv.symm_apply_apply]
    exact hu.partial_norm_le s
  · intro φ _ hc
    obtain ⟨a, rfl⟩ := (preduals₁.hom S S).weak.surjective φ
    apply congrArg preduals₁.weak
    apply hu.hom_ext
    intro i
    rw [Category.comp_id]
    apply preduals₁.weak_injective
    apply isClosed_singleton.mem_of_mapClusterPt ((preduals₁.precomp (u i)).cluster hc)
    filter_upwards [eventually_finset_mem_atTop i] with s hs
    exact congrArg preduals₁.weak (hu.inclusion_partial hs)

omit [DaggerPreadditive C] [DaggerLinear ℂ C] [CStarCategory C] in
theorem normal_entry (u : ∀ i, X i ⟶ S) (v : ∀ j, Y j ⟶ T) (i : ι) (j : κ) :
    (preduals₁.hom S T).Normal (preduals₁.hom (X i) (Y j)) (fun f => entry u v f i j) :=
  (preduals₁.precomp (u i)).comp (preduals₁.postcomp (dagger (v j)))

include hu hv preduals₁ in
/-- A uniform bound on finite rectangles suffices for arbitrary sums
in a category with a chosen W*-presentation. -/
theorem exists_of_rectangles (a : ∀ i j, X i ⟶ Y j) {M : ℝ}
    (h : ∀ s t, ‖finiteMatrix u v a s t‖ ≤ M) :
    ∃! f : S ⟶ T, ‖f‖ ≤ M ∧ ∀ i j, entry u v f i j = a i j := by
  refine (hu.matrix_criterion hv (preduals₁.hom S T).eval (preduals₁.hom S T).norm_eval a ?_ M).mpr h
  intro i j
  change IsClosed {φ | entry u v ((preduals₁.hom S T).weak.symm φ) i j = a i j}
  have hc := normal_entry preduals₁ u v i j
  unfold Duality.Normal at hc
  simpa only [EmbeddingLike.apply_eq_iff_eq] using
    (isClosed_eq hc (continuous_const (y := preduals₁.weak (a i j))))

variable {D : Type*} [Category* D] [Preadditive D] [Linear ℂ D]
  [DaggerCategory D]
  [∀ X Y : D, Norm (X ⟶ Y)]
  {preduals₂ : Presentation D} {F : C ⥤ D} [F.Additive] [F.PreservesDagger]

include hu in
theorem map {preduals₁ : Presentation C} (h : preduals₁.Normal preduals₂ F) :
    IsOrthogonalSum (fun i => F.map (u i)) where
  isometry i := by rw [← F.map_dagger, ← F.map_comp, hu.isometry, F.map_id]
  orthogonal hij := by rw [← F.map_dagger, ← F.map_comp, hu.orthogonal hij, F.map_zero]
  hom_ext {Z f g} e := by
    have ht := (h S S).tendsto (hu.tendsto_partialRange preduals₁)
    rw [F.map_id] at ht
    apply preduals₂.ext_of_approx ht
    intro s
    rw [partialRange, F.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [F.map_comp, Category.assoc, Category.assoc, e]

end WStar.IsOrthogonalSum
