module

public import WStar.Generation
public import WStar.Diagonal

/-!
# Extension of bounded natural transformations

A normal additive dagger functor carries every generating resolution to
a resolution in the target. A uniformly bounded transformation on the
generators extends diagonally to the sum and compresses to the retract.
Its bound is unchanged. The comparison on arrows into the retract
establishes naturality and independence of all choices of resolutions.
-/

@[expose] public section

open CategoryTheory TauCeti
open scoped WStar.HomNorm

namespace WStar

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [Preadditive D] [Linear ℂ D] [DaggerCategory D]
  [DaggerPreadditive D] [DaggerLinear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D]
  {I : A ⥤ C} [I.Full] {preduals₁ : Presentation C} {preduals₂ : Presentation D}
  {F targetFunctor : C ⥤ D} [F.Additive] [F.PreservesDagger] [targetFunctor.Additive] [targetFunctor.PreservesDagger]
  (hF : preduals₁.Normal preduals₂ F) (hG : preduals₁.Normal preduals₂ targetFunctor)
  (τ : I ⋙ F ⟶ I ⋙ targetFunctor) {M : ℝ} (hM : 0 ≤ M) (hτ : ∀ A, ‖τ.app A‖ ≤ M)

omit [I.Full] [Linear ℂ C] [DaggerPreadditive C] [DaggerLinear ℂ C]
    [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C] in
private theorem Resolution.sumBound {X : C} (R : Resolution.{w} I X)
    (H : C ⥤ D) [H.PreservesDagger] : ‖H.map R.isometry‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [← CStarCategory.norm_self_comp_dagger, ← H.map_dagger, ← H.map_comp, R.hr,
    H.map_id, one_pow]
  exact CStarCategory.norm_id_le_one _

include hF hG hM hτ

private theorem Resolution.sumComponent {X : C} (R : Resolution.{w} I X) :
    ∃ d : F.obj R.sum ⟶ targetFunctor.obj R.sum, ‖d‖ ≤ M ∧
      ∀ {a : A} (f : I.obj a ⟶ R.sum), F.map f ≫ d = τ.app a ≫ targetFunctor.map f := by
  have u := R.hu.map hF
  have v := R.hu.map hG
  obtain ⟨d,⟨hd,he⟩,_⟩ := u.exists_diagonal v preduals₂ (fun i => τ.app (R.label i))
    hM (fun i => hτ (R.label i))
  refine ⟨d,hd,?_⟩
  have proj (j) : d ≫ dagger (targetFunctor.map (R.inclusion j)) =
      dagger (F.map (R.inclusion j)) ≫ τ.app (R.label j) := by
    apply u.hom_ext
    intro i
    rw [← Category.assoc, he, Category.assoc, ← Category.assoc (F.map _)]
    by_cases h : i = j
    · subst j
      rw [v.isometry, u.isometry, Category.comp_id, Category.id_comp]
    rw [v.orthogonal h, u.orthogonal h, Limits.comp_zero, Limits.zero_comp]
  intro a f
  apply (daggerEquiv _ _).injective
  simp only [daggerEquiv_apply]
  apply v.hom_ext
  intro j
  have eq : (F.map f ≫ d) ≫ dagger (targetFunctor.map (R.inclusion j)) =
      (τ.app a ≫ targetFunctor.map f) ≫ dagger (targetFunctor.map (R.inclusion j)) := by
    rw [Category.assoc, proj, Category.assoc, ← Category.assoc, ← F.map_dagger,
      ← targetFunctor.map_dagger, ← F.map_comp, ← targetFunctor.map_comp]
    have e := τ.naturality (I.preimage (f ≫ dagger (R.inclusion j)))
    simpa only [Functor.comp_map, Functor.map_preimage] using e
  simpa only [dagger_comp, dagger_dagger] using congrArg dagger eq

theorem Resolution.boundedComponent {X : C} (R : Resolution.{w} I X) :
    ∃ d : F.obj X ⟶ targetFunctor.obj X, ‖d‖ ≤ M ∧
      ∀ {a : A} (f : I.obj a ⟶ X), F.map f ≫ d = τ.app a ≫ targetFunctor.map f := by
  obtain ⟨d,hd,he⟩ := R.sumComponent hF hG τ hM hτ
  refine ⟨F.map R.isometry ≫ d ≫ targetFunctor.map (dagger R.isometry), ?_, ?_⟩
  · rw [targetFunctor.map_dagger]
    exact (IsOrthogonalSum.norm_sandwich_le (R.sumBound F)
      ((CStarCategory.norm_dagger _).trans_le (R.sumBound targetFunctor)) d).trans hd
  intro a f
  rw [← Category.assoc, ← F.map_comp, ← Category.assoc, he, Category.assoc,
    ← targetFunctor.map_comp, Category.assoc, R.hr, Category.comp_id]

/-- A uniform bound is sufficient to extend to the completion. -/
theorem Generates.extend_bounded (g : Generates.{w} I) :
    ∃! t : F ⟶ targetFunctor, (∀ X, ‖t.app X‖ ≤ M) ∧ (∀ a, t.app (I.obj a) = τ.app a) := by
  choose d hd he using fun X => (Classical.choice (g X)).boundedComponent hF hG τ hM hτ
  have natural {X Y : C} (f : X ⟶ Y) : F.map f ≫ d Y = d X ≫ targetFunctor.map f := by
    obtain ⟨R⟩ := g X
    apply R.hom_ext hF
    intro i
    rw [← Category.assoc, ← F.map_comp, he Y, ← Category.assoc, he X, targetFunctor.map_comp (_ ≫ _) _,
      Category.assoc (τ.app _)]
  have ht (a : A) : d (I.obj a) = τ.app a := by
    have e := he (I.obj a) (a := a) (𝟙 _)
    erw [F.map_id, targetFunctor.map_id, Category.id_comp, Category.comp_id] at e
    exact e
  exact ⟨⟨d,@natural⟩, ⟨hd,ht⟩, fun t h => g.nat_ext hF (fun a => (h.2 a).trans (ht a).symm)⟩

end WStar
