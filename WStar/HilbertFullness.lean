module

public import WStar.Fullness
public import WStar.HilbertPresentation

/-!
# Fullness onto bounded intertwiners

For a normal faithful representation of a W*-category on Hilbert
spaces, fullness onto intertwiners of a unitary symmetry can be
checked on a generating family. No topology on the group is needed.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar.Generates

universe w h

variable {A C : Type*} [Category* A] [Category* C]
  [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  {preduals : Presentation C} {I : A ⥤ C}
  {F : C ⥤ HilbertCat.{0,h} ℂ} [F.Additive] [F.Linear ℂ] [F.PreservesDagger] [F.Faithful]

theorem full_intertwiners (g : Generates.{w} I) (n : preduals.Normal Hilbert.presentation F)
    {G : Type*} [Group G] (ρ : ∀ X : C, G →* ((F.obj X) ≃ₗᵢ[ℂ] F.obj X))
    (nat : ∀ {X Y} (f : X ⟶ Y) (k : G) x, F.map f (ρ X k x) = ρ Y k (F.map f x))
    (full : ∀ X Y : A, ∀ T : F.obj (I.obj X) →L[ℂ] F.obj (I.obj Y),
      (∀ k x, T (ρ (I.obj X) k x) = ρ (I.obj Y) k (T x)) →
        ∃ f : I.obj X ⟶ I.obj Y, F.map f = T)
    (X Y : C) (T : F.obj X →L[ℂ] F.obj Y) (hT : ∀ k x, T (ρ X k x) = ρ Y k (T x)) :
    ∃ f : X ⟶ Y, F.map f = T := by
  refine g.lift_of_compressions n T ?_
  intro V W u v
  refine full V W ((F.map v).comp (T.comp (F.map u))) ?_
  intro k x
  exact (congrArg (fun y => F.map v (T y)) (nat u k x)).trans
    ((congrArg (fun y => F.map v y) (hT k (F.map u x))).trans (nat v k _))

end WStar.Generates
