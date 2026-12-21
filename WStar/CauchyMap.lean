module

public import WStar.CauchyLift

/-!
# Arrow maps between lifted retracts

The compressed map respects composition even if different resolutions
of the same object are chosen. In particular the identity arrow gives
a canonical unitary comparison between two such choices.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar.CauchyLift

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive A] [Linear ℂ A] [Preadditive C] [Linear ℂ C] [Preadditive D] [Linear ℂ D]
  [DaggerCategory A] [DaggerCategory C] [DaggerCategory D]
  [DaggerPreadditive A] [DaggerLinear ℂ A] [∀ X Y : A, Norm (X ⟶ Y)] [CStarCategory A]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [DaggerPreadditive D] [DaggerLinear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D]
  {I : A ⥤ C} [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ] [I.PreservesDagger]
  {F : A ⥤ D} [F.Additive] [F.Linear ℂ] [F.PreservesDagger]
  {preduals₁ : Presentation C} {preduals₂ : Presentation D} {X Y Z : C}

variable (L : CauchyLift.{w} I F preduals₂ X) (M : CauchyLift.{w} I F preduals₂ Y)
  (N : CauchyLift.{w} I F preduals₂ Z) (K : CauchyLift.{w} I F preduals₂ X)
    (h : preduals₁.NormalOn preduals₂ I F)

/-- Include into the ambient sums, apply the map between sums, then
compress to the chosen target ranges. -/
def map : (X ⟶ Y) →ₗ[ℂ] (L.obj ⟶ M.obj) :=
  Linear.leftComp ℂ _ L.targetIsometry ∘ₗ Linear.rightComp ℂ _ (dagger M.targetIsometry) ∘ₗ
    L.sum.map M.sum preduals₂ ∘ₗ Linear.leftComp ℂ _ (dagger L.sourceIsometry) ∘ₗ Linear.rightComp ℂ _
      M.sourceIsometry

theorem map_def (f : X ⟶ Y) :
    L.map M f = L.targetIsometry ≫ L.sum.map M.sum preduals₂ (dagger L.sourceIsometry ≫ f ≫ M.sourceIsometry) ≫
      dagger M.targetIsometry := rfl

theorem map_dagger (f : X ⟶ Y) :
    M.map L (dagger f) = dagger (L.map M f) := by
  rw [map_def, map_def, dagger_comp, dagger_comp, dagger_dagger, ← L.sum.map_dagger M.sum]
  simp only [dagger_comp, dagger_dagger, Category.assoc]

theorem map_id : L.map L (𝟙 X) = 𝟙 L.obj := by
  rw [map_def, Category.id_comp, ← L.support, ← Category.assoc,
    ← Category.assoc, L.hs, Category.id_comp, L.hs]

include h in
theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    L.map N (f ≫ g) = L.map M f ≫ M.map N g := by
  rw [map_def, map_def, map_def]
  simp only [Category.assoc]
  rw [← Category.assoc (dagger M.targetIsometry), M.support,
    ← Category.assoc (M.sum.map M.sum preduals₂ _), ← M.sum.map_comp M.sum N.sum h,
    ← Category.assoc (L.sum.map M.sum preduals₂ _), ← L.sum.map_comp M.sum N.sum h]
  simp only [Category.assoc, reassoc_of% M.hr]

include h in
theorem normal : (preduals₁.hom X Y).Normal (preduals₂.hom L.obj M.obj) (L.map M) :=
  (preduals₂.precomp L.targetIsometry).comp ((preduals₂.postcomp (dagger M.targetIsometry)).comp
    ((L.sum.normal M.sum h).comp ((preduals₁.precomp (dagger L.sourceIsometry)).comp (preduals₁.postcomp
      M.sourceIsometry))))

include h in
theorem unitary_map_id : IsUnitary (L.map K (𝟙 X)) := by
  rw [isUnitary_iff, ← L.map_dagger K, dagger_id, ← L.map_comp K L h, ← K.map_comp L K h,
    Category.id_comp, map_id, map_id]
  exact ⟨rfl, rfl⟩

/-- The comparison between any two lifts of one object. -/
def comparison : L.obj ≅ K.obj :=
  (L.unitary_map_id K h).toIso

variable (I F preduals₂)

theorem map_single {B E : A} (f : B ⟶ E) :
    (single.{w} I F preduals₂ B).map (single I F preduals₂ E) (I.map f) = F.map f := by
  rw [map_def]
  change 𝟙 _ ≫ (singleSum.{w} I F B).map (singleSum I F E) preduals₂
    (dagger (𝟙 _) ≫ I.map f ≫ 𝟙 _) ≫ dagger (𝟙 _) = _
  simp only [dagger_id, Category.id_comp, Category.comp_id]
  have e := (singleSum.{w} I F B).entry_map (singleSum I F E) preduals₂
    (I.map f) PUnit.unit PUnit.unit
  simpa only [SumPair.coeff, IsOrthogonalSum.entry, singleSum, dagger_id, Category.id_comp,
    Category.comp_id, SumPair.onHom_map] using e

end WStar.CauchyLift
