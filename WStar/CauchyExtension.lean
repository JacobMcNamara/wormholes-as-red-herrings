module

public import WStar.CauchyMap
public import WStar.Extension

/-!
# Extending normal functors by sums and splittings

A choice of lifts yields an extension. For a full dagger embedding
generating by orthogonal sums and retracts, the only obstruction to a
normal extension to a Cauchy complete target is failure of normality
on the full image.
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

variable (L : ∀ X, CauchyLift.{w} I F preduals₂ X) (h : preduals₁.NormalOn preduals₂ I F)

/-- The functor for one choice of splitting over each object. -/
def functor : C ⥤ D where
  obj X := (L X).obj
  map {X Y} f := (L X).map (L Y) f
  map_id X := (L X).map_id
  map_comp {X Y Z} f g := (L X).map_comp (L Y) (L Z) h f g

instance additive : (functor L h).Additive where
  map_add {X Y} {f g} := map_add ((L X).map (L Y)) f g

instance linear : (functor L h).Linear ℂ where
  map_smul {X Y} f c := map_smul ((L X).map (L Y)) c f

instance daggerFunctor : (functor L h).PreservesDagger where
  map_dagger {X Y} f := (L X).map_dagger (L Y) f

/-- The given functor agrees with the one obtained from the chosen
lifts by comparison to the tautological one-term lifts. -/
def restriction : F ≅ I ⋙ functor L h :=
  NatIso.ofComponents
    (fun X => (single.{w} I F preduals₂ X).comparison (L (I.obj X)) h) (by
      intro X Y f
      let U := single.{w} I F preduals₂ X
      let V := single.{w} I F preduals₂ Y
      simp only [comparison, IsUnitary.toIso_hom]
      change F.map f ≫ V.map (L (I.obj Y)) (𝟙 _) =
        U.map (L (I.obj X)) (𝟙 _) ≫ (L (I.obj X)).map (L (I.obj Y)) (I.map f)
      rw [← map_single.{w} I F preduals₂]
      change U.map V (I.map f) ≫ V.map (L (I.obj Y)) (𝟙 _) = _
      rw [← U.map_comp V (L (I.obj Y)) h,
        ← U.map_comp (L (I.obj X)) (L (I.obj Y)) h, Category.id_comp, Category.comp_id])

/-- The normal extension for the specified lifts. -/
def extension : Extension preduals₁ preduals₂ I F where
  functor := functor L h
  normal X Y := (L X).normal (L Y) h
  restriction := restriction L h
  unitary X := by
    change IsUnitary (((single.{w} I F preduals₂ X).comparison (L (I.obj X)) h).hom)
    simp only [comparison, IsUnitary.toIso_hom]
    exact (single.{w} I F preduals₂ X).unitary_map_id (L (I.obj X)) h

include h in
theorem exists_extension (g : Generates.{w} I) (c : IsCauchyComplete.{w} D) :
    Nonempty (Extension preduals₁ preduals₂ I F) :=
  ⟨extension (fun X => Classical.choice (exists_of_resolution h c (Classical.choice (g X)))) h⟩

theorem extension_iff (g : Generates.{w} I) (c : IsCauchyComplete.{w} D) :
    Nonempty (Extension preduals₁ preduals₂ I F) ↔ preduals₁.NormalOn preduals₂ I F :=
  ⟨fun ⟨E⟩ => E.normalOn, fun h => exists_extension h g c⟩

end WStar.CauchyLift
