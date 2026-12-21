module

public import WStar.NormalFunctor

/-!
# Inducing preduals in a larger hom universe

For example, a natural transformation can live in a larger universe than
its representing arrow. Lift the underlying Banach predual along the
usual universe equivalence. Both the embedding on arrows and its inverse
remain weak-star continuous.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace WStar

universe t v

/-- The dual of a universe lift is canonically isometric to the old dual. -/
def uliftDual (E : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    StrongDual ℂ E ≃ₗᵢ[ℂ] StrongDual ℂ (ULift.{t} E) where
  toFun f := f.comp (ContinuousLinearEquiv.ulift : ULift.{t} E ≃L[ℂ] E).toContinuousLinearMap
  invFun g :=
    g.comp (ContinuousLinearEquiv.ulift : ULift.{t} E ≃L[ℂ] E).symm.toContinuousLinearMap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    let g := f.comp (ContinuousLinearEquiv.ulift : ULift.{t} E ≃L[ℂ] E).toContinuousLinearMap
    exact le_antisymm (g.opNorm_le_bound (norm_nonneg f) (fun x => f.le_opNorm x.down))
      (f.opNorm_le_bound (norm_nonneg g) (fun x => g.le_opNorm (ULift.up x)))

namespace Presentation

variable {C : Type*} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [∀ X Y : C, Norm (X ⟶ Y)]
  {A : Type*} [Category.{max t v} A] [Preadditive A] [Linear ℂ A]
    [∀ X Y : A, Norm (X ⟶ Y)]
  (preduals : Presentation C) (i : A ⥤ C) [i.Full] [i.Faithful] [i.Additive] [i.Linear ℂ]
  (hi : ∀ {X Y : A} (f : X ⟶ Y), ‖i.map f‖ = ‖f‖)

def liftedHom (X Y : A) : Duality.{max t v} (X ⟶ Y) where
  pre := ULift.{t} (preduals.hom (i.obj X) (i.obj Y)).pre
  eval := (LinearEquiv.ofBijective (i.mapLinearMap ℂ) ⟨i.map_injective,i.map_surjective⟩).trans
    ((preduals.hom (i.obj X) (i.obj Y)).eval.trans (uliftDual.{t} _).toLinearEquiv)
  norm_eval f := ((uliftDual.{t} (preduals.hom (i.obj X) (i.obj Y)).pre).norm_map
    ((preduals.hom _ _).eval (i.map f))).trans
    (((preduals.hom _ _).norm_eval (i.map f)).trans (hi f))

theorem lifted_map_normal (X Y : A) :
    (liftedHom.{t} preduals i hi X Y).Normal (preduals.hom (i.obj X) (i.obj Y)) i.map := by
  apply WeakDual.continuous_of_continuous_eval
  intro x
  refine (WeakDual.eval_continuous (ULift.up x)).congr (fun φ => ?_)
  exact congrArg (fun ψ : WeakDual ℂ (liftedHom.{t} preduals i hi X Y).pre => ψ (ULift.up x))
    ((liftedHom.{t} preduals i hi X Y).weak.apply_symm_apply φ).symm

theorem lifted_preimage_normal (X Y : A) :
    (preduals.hom (i.obj X) (i.obj Y)).Normal (liftedHom.{t} preduals i hi X Y) i.preimage := by
  apply WeakDual.continuous_of_continuous_eval
  intro x
  refine (WeakDual.eval_continuous x.down).congr (fun φ => ?_)
  change φ x.down = preduals.weak (i.map (i.preimage ((preduals.hom _ _).weak.symm φ))) x.down
  rw [i.map_preimage]
  exact congrArg (fun ψ : WeakDual ℂ (preduals.hom (i.obj X) (i.obj Y)).pre => ψ x.down)
    ((preduals.hom _ _).weak.apply_symm_apply φ).symm

/-- Induced presentation when morphisms in A live in a larger universe than in C. -/
def inducedLarge : Presentation A where
  hom := liftedHom.{t} preduals i hi
  precomp {X Y Z} f := by
    have h := (lifted_preimage_normal.{t} preduals i hi X Z).comp
      ((preduals.precomp (i.map f)).comp (lifted_map_normal.{t} preduals i hi Y Z))
    simpa only [Function.comp_def, ← i.map_comp, i.preimage_map] using h
  postcomp {X Y Z} g := by
    have h := (lifted_preimage_normal.{t} preduals i hi X Z).comp
      ((preduals.postcomp (i.map g)).comp (lifted_map_normal.{t} preduals i hi X Y))
    simpa only [Function.comp_def, ← i.map_comp, i.preimage_map] using h

theorem normal_inducedLarge : (inducedLarge.{t} preduals i hi).Normal preduals i :=
  lifted_map_normal.{t} preduals i hi

end Presentation
end WStar
