module

public import WStar.NormalFunctor
public import TauCeti.Analysis.CStarAlgebra.Category.Functor

/-!
# Reflection of normality by a faithful normal functor

An injective normal linear map detects normality of bounded linear
maps into its source. In particular a faithful normal functor detects
normality of linear dagger functors, and a normal unitary equivalence
has normal inverse.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar

/-- Detect normality by a single injective normal observation. -/
theorem Duality.normal_of_injective {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module ℂ A] [Module ℂ B] [Module ℂ C] [Norm A] [Norm B] [Norm C]
    (a : Duality A) (b : Duality B) (c : Duality C) (L : A →ₗ[ℂ] B) {M : ℝ}
    (hL : ∀ x, ‖L x‖ ≤ M * ‖x‖) (p : B →ₗ[ℂ] C)
    (hp : b.Normal c p) (hinj : Function.Injective p)
    (h : a.Normal c (fun x => p (L x))) : a.Normal b L :=
  a.normal_of_family b (fun _ : Unit => c) L hL (fun _ => p) (fun _ => hp)
    (fun _ hy => hinj ((hy ()).trans (map_zero p).symm)) (fun _ => h)

namespace Presentation

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Linear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  [Preadditive D] [Linear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)]
  [Preadditive E] [Linear ℂ E] [∀ X Y : E, Norm (X ⟶ Y)]
  {preduals₁ : Presentation C} {preduals₂ : Presentation D} {preduals₃ : Presentation E}

theorem normal_id (preduals₁ : Presentation C) : preduals₁.Normal preduals₁ (𝟭 C) := by
  intro X Y
  change Continuous fun φ => (preduals₁.hom X Y).weak ((preduals₁.hom X Y).weak.symm φ)
  simp only [LinearEquiv.apply_symm_apply]
  exact continuous_id

theorem Normal.of_iso {F H : C ⥤ D} (n : preduals₁.Normal preduals₂ F) (e : F ≅ H) :
    preduals₁.Normal preduals₂ H := by
  intro X Y
  have eq : (H.map : (X ⟶ Y) → _) =
      fun f => e.inv.app X ≫ F.map f ≫ e.hom.app Y := by
    funext f
    rw [e.hom.naturality, ← Category.assoc, e.inv_hom_id_app, Category.id_comp]
  rw [eq]
  exact (preduals₂.precomp (e.inv.app X)).comp ((preduals₂.postcomp (e.hom.app Y)).comp (n X Y))

variable [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C] [CStarCategory C]
  [DaggerCategory D] [DaggerPreadditive D] [DaggerLinear ℂ D] [CStarCategory D]

theorem Normal.of_comp_faithful {F : C ⥤ D} {H : D ⥤ E}
    [F.Additive] [F.Linear ℂ] [F.PreservesDagger] [H.Additive] [H.Linear ℂ] [H.Faithful]
    (n : preduals₂.Normal preduals₃ H) (m : preduals₁.Normal preduals₃ (F ⋙ H)) :
      preduals₁.Normal preduals₂ F := by
  intro X Y
  exact (preduals₁.hom X Y).normal_of_injective (preduals₂.hom _ _) (preduals₃.hom _ _) (F.mapLinearMap ℂ)
    (M := 1) (fun f => by rw [one_mul]; exact F.norm_map_le f) (H.mapLinearMap ℂ)
    (n _ _) H.map_injective (m X Y)

/-- A normal equivalence whose inverse preserves the dagger is
automatically normal in the reverse direction. -/
theorem Normal.inverse (e : C ≌ D) [e.functor.Additive] [e.functor.Linear ℂ]
    [e.inverse.PreservesDagger] (n : preduals₁.Normal preduals₂ e.functor) :
      preduals₂.Normal preduals₁ e.inverse :=
  n.of_comp_faithful ((normal_id preduals₂).of_iso e.counitIso.symm)

end Presentation
end WStar
