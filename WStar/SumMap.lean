module

public import WStar.SumBound

/-!
# The induced linear dagger maps on orthogonal sums

Existence follows from the uniform finite rectangle bound by
Banach–Alaoglu on the target hom space.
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

variable (preduals : Presentation D)

include preduals in
theorem exists_map (f : R.src ⟶ S.src) :
    ∃! g : R.tgt ⟶ S.tgt, ‖g‖ ≤ ‖f‖ ∧
      ∀ i j, entry R.targetInclusion S.targetInclusion g i j = R.coeff S f i j :=
  R.hv.exists_of_rectangles S.hv preduals (R.coeff S f) (R.norm_rectangle_le S f)

def arrow (f : R.src ⟶ S.src) : R.tgt ⟶ S.tgt :=
  (R.exists_map S preduals f).exists.choose

theorem entry_arrow (f : R.src ⟶ S.src) (i : R.Index) (j : S.Index) :
    entry R.targetInclusion S.targetInclusion (R.arrow S preduals f) i j = R.coeff S f i j :=
  (R.exists_map S preduals f).exists.choose_spec.2 i j

/-- Apply the original functor entrywise. -/
def map : (R.src ⟶ S.src) →ₗ[ℂ] (R.tgt ⟶ S.tgt) where
  toFun := R.arrow S preduals
  map_add' f g := by
    apply R.hv.entry_ext S.hv
    intro i j
    rw [entry_arrow]
    have e (a b : R.tgt ⟶ S.tgt) :
        entry R.targetInclusion S.targetInclusion (a + b) i j = entry R.targetInclusion S.targetInclusion a
          i j + entry R.targetInclusion S.targetInclusion b i j := by
      simp only [entry, Preadditive.add_comp, Preadditive.comp_add]
    rw [e, entry_arrow, entry_arrow]
    simp only [coeff, entry, Preadditive.add_comp, Preadditive.comp_add, map_add]
  map_smul' c f := by
    apply R.hv.entry_ext S.hv
    intro i j
    rw [entry_arrow, RingHom.id_apply]
    have e (a : R.tgt ⟶ S.tgt) :
        entry R.targetInclusion S.targetInclusion (c • a) i j = c • entry R.targetInclusion S.targetInclusion
          a i j := by
      simp only [entry, Linear.smul_comp, Linear.comp_smul]
    rw [e, entry_arrow]
    simp only [coeff, entry, Linear.smul_comp, Linear.comp_smul, map_smul]

theorem entry_map (f : R.src ⟶ S.src) (i : R.Index) (j : S.Index) :
    entry R.targetInclusion S.targetInclusion (R.map S preduals f) i j = R.coeff S f i j :=
  R.entry_arrow S preduals f i j

theorem norm_map_le (f : R.src ⟶ S.src) : ‖R.map S preduals f‖ ≤ ‖f‖ :=
  (R.exists_map S preduals f).exists.choose_spec.1

theorem map_id : R.map R preduals (𝟙 R.src) = 𝟙 R.tgt := by
  apply R.hv.entry_ext R.hv
  intro i j
  rw [entry_map, coeff, entry, entry, Category.id_comp, Category.id_comp]
  by_cases hij : i = j
  · subst j
    rw [R.hu.isometry, R.hv.isometry, ← I.map_id, onHom_map, F.map_id]
  · rw [R.hu.orthogonal hij, R.hv.orthogonal hij, map_zero]

theorem map_dagger (f : R.src ⟶ S.src) :
    S.map R preduals (dagger f) = dagger (R.map S preduals f) := by
  apply S.hv.entry_ext R.hv
  intro j i
  rw [entry_map, entry_dagger, entry_map, coeff_dagger]

end WStar.SumPair
