module

public import WStar.Generation
public import TauCeti.Analysis.CStarAlgebra.Category.Functor

/-!
# Fullness from bounded matrix entries on generators

A faithful linear dagger functor between C*-categories is isometric.
Consequently an operator between images of orthogonal sums lifts if
each entry lifts. Finite rectangles are bounded by the operator norm
in the target and hence by that same bound in the source. Compression
then treats arbitrary summands.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [Preadditive D] [Linear ℂ D] [DaggerCategory D]
  [DaggerPreadditive D] [DaggerLinear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D]
  {preduals₁ : Presentation C} {preduals₂ : Presentation D}
  {F : C ⥤ D} [F.Additive] [F.Linear ℂ] [F.PreservesDagger] [F.Faithful]
  (h : preduals₁.Normal preduals₂ F)

namespace IsOrthogonalSum

variable {ι κ : Type*} {X : ι → C} {Y : κ → C} {S T : C}
  {u : ∀ i, X i ⟶ S} {v : ∀ j, Y j ⟶ T}
  (hu : IsOrthogonalSum u) (hv : IsOrthogonalSum v)

include hu hv h in
theorem lift_of_entries (f : F.obj S ⟶ F.obj T)
    (h₀ : ∀ i j, ∃ a : X i ⟶ Y j,
      F.map a = F.map (u i) ≫ f ≫ dagger (F.map (v j))) :
    ∃ a : S ⟶ T, F.map a = f := by
  choose a ha using h₀
  have hx := hu.map h
  have hy := hv.map h
  have hb (s : Finset ι) (t : Finset κ) : ‖finiteMatrix u v a s t‖ ≤ ‖f‖ := by
    rw [← F.norm_map]
    simp only [finiteMatrix, F.map_sum, F.map_comp, F.map_dagger, ha]
    exact hx.finiteMatrix_entries_norm_le hy f s t
  obtain ⟨b, ⟨_, he⟩, _⟩ := hu.exists_of_rectangles hv preduals₁ a hb
  refine ⟨b, hx.entry_ext hy fun i j => ?_⟩
  specialize ha i j
  rw [← he] at ha
  simpa only [entry, F.map_comp, F.map_dagger] using ha

end IsOrthogonalSum

include h in
/-- It is enough to lift all compressions against arrows to and from
the generating subcategory. -/
theorem Generates.lift_of_compressions {I : A ⥤ C} (g : Generates.{w} I)
    {X Y : C} (f : F.obj X ⟶ F.obj Y)
    (hf : ∀ {V W} (u : I.obj V ⟶ X) (v : Y ⟶ I.obj W),
      ∃ a : I.obj V ⟶ I.obj W, F.map a = F.map u ≫ f ≫ F.map v) :
    ∃ a : X ⟶ Y, F.map a = f := by
  obtain ⟨R⟩ := g X
  obtain ⟨S⟩ := g Y
  obtain ⟨a, ha⟩ := R.hu.lift_of_entries h S.hu
    (F.map (dagger R.isometry) ≫ f ≫ F.map S.isometry) (fun i j => by
      simpa only [F.map_comp, F.map_dagger, Category.assoc] using
        hf (R.inclusion i ≫ dagger R.isometry) (S.isometry ≫ dagger (S.inclusion j)))
  refine ⟨R.isometry ≫ a ≫ dagger S.isometry, ?_⟩
  rw [F.map_comp, F.map_comp, ha, Category.assoc, Category.assoc, ← F.map_comp,
    S.hr, F.map_id, Category.comp_id, ← Category.assoc, ← F.map_comp, R.hr, F.map_id,
    Category.id_comp]

end WStar
