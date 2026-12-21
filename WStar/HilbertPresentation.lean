module

public import TauCeti.Analysis.InnerProductSpace.Category
public import WStar.Presentation
public import WStar.Transport

/-!
# The coefficient predual of the category of Hilbert spaces

A bounded operator is the one-coordinate case of a bounded family.
The matrix coefficients give the predual, and precomposition and
postcomposition preserve it by precomposing a vector and applying
the Hilbert adjoint, respectively.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open WStar.OperatorPredual

namespace WStar.Hilbert

universe v

variable (X Y : HilbertCat.{0,v} ℂ)

/-- The full space of operator families indexed by the one-point type. -/
abbrev operators : Submodule ℂ (Family (fun _ : Unit => X) (fun _ : Unit => Y)) := ⊤

def singletonFamily (f : X ⟶ Y) : Family (fun _ : Unit => X) (fun _ : Unit => Y) :=
  ⟨fun _ => f, memℓp_infty ⟨‖f‖, by rintro _ ⟨i, rfl⟩; exact le_rfl⟩⟩

/-- Realize every Hilbert space arrow as a one-coordinate family. -/
def singleton : (X ⟶ Y) ≃ₗᵢ[ℂ] operators X Y where
  toFun f := ⟨singletonFamily X Y f, Submodule.mem_top⟩
  invFun f := f.val ()
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    apply lp.ext
    funext i
    cases i
    rfl
  map_add' f g := by apply Subtype.ext; apply lp.ext; rfl
  map_smul' c f := by apply Subtype.ext; apply lp.ext; rfl
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · rw [← Submodule.norm_coe]
      exact lp.norm_le_of_forall_le' _ (fun _ => le_rfl)
    · rw [← Submodule.norm_coe]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (singletonFamily X Y f) ()

def duality : Duality (X ⟶ Y) where
  pre := space (operators X Y)
  eval := (singleton X Y).toLinearEquiv.trans
    (dualEquiv (operators X Y) (fun _ => Submodule.mem_top)).toLinearEquiv
  norm_eval f := (evaluate_norm _ _).trans ((singleton X Y).norm_map f)

variable {X Y} {Z : HilbertCat.{0,v} ℂ}

theorem normal_precomp (f : X ⟶ Y) :
    (duality Y Z).Normal (duality X Z) (fun g => f ≫ g) := by
  let k : (Y ⟶ Z) →L[ℂ] (X ⟶ Z) :=
    (Linear.leftComp ℂ Z f).mkContinuous ‖f‖ (CStarCategory.norm_comp_le f)
  refine continuous_evaluate_transport (operators Y Z) (operators X Z)
    (singleton Y Z) (singleton X Z) k ?_ (g := (duality Y Z).weak.symm) ?_
  · intro i x y
    exact ⟨i, f x, y, fun _ => rfl⟩
  · change Continuous fun φ => (duality Y Z).weak ((duality Y Z).weak.symm φ)
    simp only [LinearEquiv.apply_symm_apply]
    exact continuous_id

theorem normal_postcomp (g : Y ⟶ Z) :
    (duality X Y).Normal (duality X Z) (fun f => f ≫ g) := by
  let k : (X ⟶ Y) →L[ℂ] (X ⟶ Z) :=
    (Linear.rightComp ℂ X g).mkContinuous ‖g‖
      (fun f => (CStarCategory.norm_comp_le f g).trans_eq (mul_comm _ _))
  refine continuous_evaluate_transport (operators X Y) (operators X Z)
    (singleton X Y) (singleton X Z) k ?_ (g := (duality X Y).weak.symm) ?_
  · intro i x y
    exact ⟨i, x, ContinuousLinearMap.adjoint g y,
      fun f => (ContinuousLinearMap.adjoint_inner_left g (f x) y).symm⟩
  · change Continuous fun φ => (duality X Y).weak ((duality X Y).weak.symm φ)
    simp only [LinearEquiv.apply_symm_apply]
    exact continuous_id

/-- The standard W*-presentation on complex Hilbert spaces. -/
def presentation : Presentation (HilbertCat.{0,v} ℂ) where
  hom := duality
  precomp := normal_precomp
  postcomp := normal_postcomp

theorem category : WStarCategory (HilbertCat.{0,v} ℂ) := presentation.category

end WStar.Hilbert
