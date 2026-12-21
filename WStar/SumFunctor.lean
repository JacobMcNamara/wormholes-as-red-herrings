module

public import WStar.SumMap
public import WStar.NormalRestriction

/-!
# Functoriality on orthogonal sums

An arrow between two sums is tested on all pairs of summands.
Normality on those tests gives normality on the full hom space.
For products, insert partial resolutions of the middle identity
and use normality to pass to the limit.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped WStar.HomNorm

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
  (R S T : SumPair.{w} I F)

open Filter

variable {preduals₁ : Presentation C} {preduals₂ : Presentation D} (h : preduals₁.NormalOn preduals₂ I F)

include h in
theorem normal : (preduals₁.hom R.src S.src).Normal (preduals₂.hom R.tgt S.tgt) (R.map S preduals₂) := by
  let U (a : R.Index × S.Index) := F.obj (R.label a.1)
  let V (a : R.Index × S.Index) := F.obj (S.label a.2)
  let test (a : R.Index × S.Index) : (R.tgt ⟶ S.tgt) →ₗ[ℂ] (U a ⟶ V a) :=
    Linear.leftComp ℂ (V a) (R.targetInclusion a.1) ∘ₗ Linear.rightComp ℂ R.tgt (dagger (S.targetInclusion a.2))
  refine (preduals₁.hom R.src S.src).normal_of_family (preduals₂.hom R.tgt S.tgt)
    (fun a => preduals₂.hom (U a) (V a)) (R.map S preduals₂) (M := 1) ?_ test ?_ ?_ ?_
  · intro f
    rw [one_mul]
    exact R.norm_map_le S preduals₂ f
  · intro a
    exact normal_entry preduals₂ R.targetInclusion S.targetInclusion a.1 a.2
  · intro f hf
    apply R.hv.entry_ext S.hv
    intro i j
    apply (show entry R.targetInclusion S.targetInclusion f i j = 0 from hf (i, j)).trans
    simp [entry]
  · rintro ⟨i,j⟩
    change (preduals₁.hom R.src S.src).Normal (preduals₂.hom (F.obj (R.label i)) (F.obj (S.label j)))
      (fun f => entry R.targetInclusion S.targetInclusion (R.map S preduals₂ f) i j)
    simp_rw [entry_map]
    exact (h (R.label i) (S.label j)).comp (normal_entry preduals₁ R.sourceInclusion S.sourceInclusion i j)

theorem map_partial_comp (preduals₂ : Presentation D) (f : R.src ⟶ S.src) (g : S.src ⟶ T.src)
    (s : Finset S.Index) :
    R.map T preduals₂ (f ≫ partialRange S.sourceInclusion s ≫ g) =
      R.map S preduals₂ f ≫ partialRange S.targetInclusion s ≫ S.map T preduals₂ g := by
  apply R.hv.entry_ext T.hv
  intro i k
  rw [entry_map, R.coeff_partial_comp S T, entry_partial_comp]
  simp only [entry_map]

include h in
theorem map_comp (f : R.src ⟶ S.src) (g : S.src ⟶ T.src) :
    R.map T preduals₂ (f ≫ g) = R.map S preduals₂ f ≫ S.map T preduals₂ g := by
  have a := (R.normal T h).tendsto
    ((preduals₁.precomp f).tendsto ((preduals₁.postcomp g).tendsto (S.hu.tendsto_partialRange preduals₁)))
  have b := (preduals₂.precomp (R.map S preduals₂ f)).tendsto
    ((preduals₂.postcomp (S.map T preduals₂ g)).tendsto (S.hv.tendsto_partialRange preduals₂))
  simp only [Category.id_comp, R.map_partial_comp S T] at a b
  exact preduals₂.weak_injective (tendsto_nhds_unique a b)

end WStar.SumPair
