module

public import WStar.Presentation
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Normal functors and preduals on fully faithful subcategories
-/

@[expose] public noncomputable section

open CategoryTheory

namespace WStar.Presentation

universe v v' v''

variable {C : Type*} [Category.{v} C] [Preadditive C] [Linear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  {D : Type*} [Category.{v'} D] [Preadditive D] [Linear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)]
  {E : Type*} [Category.{v''} E] [Preadditive E] [Linear ℂ E] [∀ X Y : E, Norm (X ⟶ Y)]

/-- Normality means weak-star continuity on every hom space. -/
def Normal (preduals₁ : Presentation C) (preduals₂ : Presentation D) (F : C ⥤ D) : Prop :=
  ∀ X Y, (preduals₁.hom X Y).Normal (preduals₂.hom (F.obj X) (F.obj Y)) F.map

theorem Normal.comp {preduals₁ : Presentation C} {preduals₂ : Presentation D} {preduals₃ : Presentation E}
    {F : C ⥤ D} {secondFunctor : D ⥤ E} (hg : preduals₂.Normal preduals₃ secondFunctor) (hf : preduals₁.Normal preduals₂ F) :
    preduals₁.Normal preduals₃ (F ⋙ secondFunctor) :=
  fun X Y => (hg _ _).comp (hf X Y)

section Induced

variable {A : Type*} [Category.{v} A] [Preadditive A] [Linear ℂ A] [∀ X Y : A, Norm (X ⟶ Y)]
  (preduals₁ : Presentation C) (i : A ⥤ C) [i.Full] [i.Faithful] [i.Additive] [i.Linear ℂ]
  (hi : ∀ {X Y : A} (f : X ⟶ Y), ‖i.map f‖ = ‖f‖)

def inducedHom (X Y : A) : Duality.{v} (X ⟶ Y) where
  pre := (preduals₁.hom (i.obj X) (i.obj Y)).pre
  eval := (LinearEquiv.ofBijective (i.mapLinearMap ℂ)
    ⟨i.map_injective, i.map_surjective⟩).trans (preduals₁.hom (i.obj X) (i.obj Y)).eval
  norm_eval f := ((preduals₁.hom _ _).norm_eval (i.map f)).trans (hi f)

theorem weak_induced_symm {X Y : A}
    (φ : WeakDual ℂ (preduals₁.hom (i.obj X) (i.obj Y)).pre) :
    i.map ((preduals₁.inducedHom i hi X Y).weak.symm φ) = (preduals₁.hom _ _).weak.symm φ := by
  apply (preduals₁.hom _ _).weak.injective
  exact ((preduals₁.inducedHom i hi X Y).weak.apply_symm_apply φ).trans
    ((preduals₁.hom _ _).weak.apply_symm_apply φ).symm

/-- Transport across a fully faithful isometric linear functor.
Here the two hom universes agree. -/
def induced : Presentation A where
  hom := preduals₁.inducedHom i hi
  precomp {X Y Z} f := by
    have hn := preduals₁.precomp (Z := i.obj Z) (i.map f)
    unfold Duality.Normal at hn ⊢
    refine hn.congr fun φ => congrArg preduals₁.weak ?_
    exact ((i.map_comp f _).trans (congrArg (i.map f ≫ ·)
      (preduals₁.weak_induced_symm i hi φ))).symm
  postcomp {X Y Z} g := by
    have hn := preduals₁.postcomp (X := i.obj X) (i.map g)
    unfold Duality.Normal at hn ⊢
    refine hn.congr fun φ => congrArg preduals₁.weak ?_
    exact ((i.map_comp _ g).trans (congrArg (· ≫ i.map g)
      (preduals₁.weak_induced_symm i hi φ))).symm

theorem normal_induced : (preduals₁.induced i hi).Normal preduals₁ i := by
  intro X Y
  change Continuous fun φ => preduals₁.weak (i.map ((preduals₁.inducedHom i hi X Y).weak.symm φ))
  refine continuous_id.congr fun φ => ?_
  exact ((congrArg preduals₁.weak (preduals₁.weak_induced_symm i hi φ)).trans
    ((preduals₁.hom _ _).weak.apply_symm_apply φ)).symm

theorem normal_preimage (X Y : A) :
    (preduals₁.hom (i.obj X) (i.obj Y)).Normal ((preduals₁.induced i hi).hom X Y) i.preimage := by
  change Continuous fun φ => preduals₁.weak (i.map (i.preimage ((preduals₁.hom (i.obj X)
    (i.obj Y)).weak.symm φ)))
  simp_rw [i.map_preimage]
  exact continuous_id.congr fun φ => ((preduals₁.hom _ _).weak.apply_symm_apply φ).symm

end Induced
end WStar.Presentation
