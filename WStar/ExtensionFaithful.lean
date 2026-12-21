module

public import WStar.Extension
public import WStar.Generation

/-!
# Faithfulness detected on generators

A retract of an orthogonal sum is tested by its matrix entries.
If the generating inclusion is full and a functor acts faithfully
on the generators, all its arrow maps are injective.
-/

public section

open CategoryTheory TauCeti

namespace WStar

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive C] [DaggerCategory C] {I : A ⥤ C} [I.Full]

theorem Generates.faithful (g : Generates.{w} I) (H : C ⥤ D) [(I ⋙ H).Faithful] :
    H.Faithful where
  map_injective {X Y f h} e := by
    have detect {U V : A} {a b : I.obj U ⟶ I.obj V} (he : H.map a = H.map b) : a = b := by
      have hp : I.preimage a = I.preimage b := by
        apply (I ⋙ H).map_injective
        simpa only [Functor.comp_map, Functor.map_preimage] using he
      exact (I.map_preimage a).symm.trans ((congrArg I.map hp).trans (I.map_preimage b))
    obtain ⟨R⟩ := g X
    obtain ⟨S⟩ := g Y
    have he : dagger R.isometry ≫ f ≫ S.isometry = dagger R.isometry ≫ h ≫ S.isometry := by
      apply R.hu.entry_ext S.hu
      intro i j
      apply detect
      simp only [IsOrthogonalSum.entry, H.map_comp, e]
    have eq := congrArg (fun k => R.isometry ≫ k ≫ dagger S.isometry) he
    simpa only [Category.assoc, reassoc_of% R.hr, S.hr, Category.comp_id] using eq

variable [Linear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  [Preadditive D] [Linear ℂ D] [DaggerCategory D] [∀ X Y : D, Norm (X ⟶ Y)]
  {preduals₁ : Presentation C} {preduals₂ : Presentation D} {F : A ⥤ D} [F.Faithful]

theorem Extension.faithful (E : Extension preduals₁ preduals₂ I F) (g : Generates.{w} I) :
    E.functor.Faithful := by
  let := Functor.Faithful.of_iso E.restriction
  exact g.faithful E.functor

end WStar
