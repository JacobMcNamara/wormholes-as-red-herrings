module

public import Wormholes.GermCylinder
public import Wormholes.GermCylinderLift
public import Mathlib.Tactic.Ring

/-!
# Germs of product maps between slices at s and t

Fix a spatial homeomorphism e ∶ X ≃ Y. The maps
(s + r, x) ↦ (t + r, e(x)) and (s + r, x) ↦ (t − r, e(x))
give germs along {s} × X. For e = id the first is a time
translation. Here we work on the underlying topological spaces.
Preservation of an 𝓧-structure requires a separate check.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open Set Filter

/-- The slice at time s. Either end of a finite cylinder has this form. -/
def level (s : ℝ) (X : Type*) : Set (ℝ × X) := {z | z.1 = s}

theorem level_zero (X : Type*) : level 0 X = zero X := rfl

def levelHomeomorph (s : ℝ) (X : Type*) [TopologicalSpace X] : X ≃ₜ level s X where
  toFun x := ⟨(s,x), rfl⟩
  invFun z := z.val.2
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext z.property.symm rfl)
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

theorem levelHomeomorph_apply (s : ℝ) (X : Type*) [TopologicalSpace X] (x : X) :
    (levelHomeomorph s X x).val = (s,x) := rfl

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def translationProdHomeomorph (s t : ℝ) (e : X ≃ₜ Y) : (ℝ × X) ≃ₜ (ℝ × Y) where
  toFun p := (t + (p.1 - s), e p.2)
  invFun p := (s + (p.1 - t), e.symm p.2)
  left_inv p := Prod.ext (by dsimp; ring) (e.symm_apply_apply _)
  right_inv p := Prod.ext (by dsimp; ring) (e.apply_symm_apply _)
  continuous_toFun := (continuous_const.add (continuous_fst.sub continuous_const)).prodMk
    (e.continuous.comp continuous_snd)
  continuous_invFun := (continuous_const.add (continuous_fst.sub continuous_const)).prodMk
    (e.symm.continuous.comp continuous_snd)

def reflectionProdHomeomorph (s t : ℝ) (e : X ≃ₜ Y) : (ℝ × X) ≃ₜ (ℝ × Y) where
  toFun p := (t - (p.1 - s), e p.2)
  invFun p := (s - (p.1 - t), e.symm p.2)
  left_inv p := Prod.ext (by dsimp; ring) (e.symm_apply_apply _)
  right_inv p := Prod.ext (by dsimp; ring) (e.apply_symm_apply _)
  continuous_toFun := (continuous_const.sub (continuous_fst.sub continuous_const)).prodMk
    (e.continuous.comp continuous_snd)
  continuous_invFun := (continuous_const.sub (continuous_fst.sub continuous_const)).prodMk
    (e.symm.continuous.comp continuous_snd)

def translationProdMap (s t : ℝ) (e : X ≃ₜ Y) : Map (level s X) (level t Y) where
  partialHomeomorph := (translationProdHomeomorph s t e).toOpenPartialHomeomorph
  source := subset_univ _
  target := subset_univ _
  maps p hp := show t + (p.1 - s) = t by rw [show p.1 = s from hp, sub_self, add_zero]
  back p hp := show s + (p.1 - t) = s by rw [show p.1 = t from hp, sub_self, add_zero]

def reflectionProdMap (s t : ℝ) (e : X ≃ₜ Y) : Map (level s X) (level t Y) where
  partialHomeomorph := (reflectionProdHomeomorph s t e).toOpenPartialHomeomorph
  source := subset_univ _
  target := subset_univ _
  maps p hp := show t - (p.1 - s) = t by rw [show p.1 = s from hp, sub_self, sub_zero]
  back p hp := show s - (p.1 - t) = s by rw [show p.1 = t from hp, sub_self, sub_zero]

theorem translationProdMap_apply (s t : ℝ) (e : X ≃ₜ Y) (p : ℝ × X) :
    (translationProdMap s t e).partialHomeomorph p = (t + (p.1 - s), e p.2) := rfl

theorem reflectionProdMap_apply (s t : ℝ) (e : X ≃ₜ Y) (p : ℝ × X) :
    (reflectionProdMap s t e).partialHomeomorph p = (t - (p.1 - s), e p.2) := rfl

/-- The germ of the product of translation by t − s with e. -/
def translationProd (s t : ℝ) (e : X ≃ₜ Y) : Arrow (level s X) (level t Y) := Arrow.mk (translationProdMap s t e)

/-- The germ of (s + r, x) ↦ (t − r, e(x)). -/
def reflectionProd (s t : ℝ) (e : X ≃ₜ Y) : Arrow (level s X) (level t Y) :=
  Arrow.mk (reflectionProdMap s t e)

theorem translationProd_trans_translationProd (s t u : ℝ) (e : X ≃ₜ Y) (f : Y ≃ₜ Z) :
    (translationProd s t e).trans (translationProd t u f) = translationProd s u (e.trans f) := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall fun p => Prod.ext
    (show u + (t + (p.1 - s) - t) = u + (p.1 - s) by ring) rfl

theorem translationProd_trans_reflectionProd (s t u : ℝ) (e : X ≃ₜ Y) (f : Y ≃ₜ Z) :
    (translationProd s t e).trans (reflectionProd t u f) = reflectionProd s u (e.trans f) := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall fun p => Prod.ext
    (show u - (t + (p.1 - s) - t) = u - (p.1 - s) by ring) rfl

theorem reflectionProd_trans_translationProd (s t u : ℝ) (e : X ≃ₜ Y) (f : Y ≃ₜ Z) :
    (reflectionProd s t e).trans (translationProd t u f) = reflectionProd s u (e.trans f) := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall fun p => Prod.ext
    (show u + (t - (p.1 - s) - t) = u - (p.1 - s) by ring) rfl

theorem reflectionProd_trans_reflectionProd (s t u : ℝ) (e : X ≃ₜ Y) (f : Y ≃ₜ Z) :
    (reflectionProd s t e).trans (reflectionProd t u f) = translationProd s u (e.trans f) := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall fun p => Prod.ext
    (show u - (t - (p.1 - s) - t) = u + (p.1 - s) by ring) rfl

theorem translationProd_refl (s : ℝ) (X : Type*) [TopologicalSpace X] :
    translationProd s s (Homeomorph.refl X) = Arrow.refl (level s X) := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall fun p => Prod.ext (show s + (p.1 - s) = p.1 by ring) rfl

theorem translationProd_symm (s t : ℝ) (e : X ≃ₜ Y) : (translationProd s t e).symm =
    translationProd t s e.symm :=
  Arrow.mk_eq.mpr fun _ _ => EventuallyEq.rfl

theorem reflectionProd_symm (s t : ℝ) (e : X ≃ₜ Y) : (reflectionProd s t e).symm = reflectionProd t s e.symm :=
  Arrow.mk_eq.mpr fun _ _ => EventuallyEq.rfl

theorem translationProd_zero (e : X ≃ₜ Y) : translationProd 0 0 e = vertical e := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall fun p => Prod.ext (show 0 + (p.1 - 0) = p.1 by ring) rfl

theorem reflectionProd_zero (e : X ≃ₜ Y) : reflectionProd 0 0 e = reflected e := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall fun p => Prod.ext (show 0 - (p.1 - 0) = -p.1 by ring) rfl

theorem translationProd_onSlice (s t : ℝ) (e : X ≃ₜ Y) (x : X) :
    (translationProd s t e).onSlice (levelHomeomorph s X x) = levelHomeomorph t Y (e x) :=
  Subtype.ext (Prod.ext (show t + (s - s) = t by ring) rfl)

theorem reflectionProd_onSlice (s t : ℝ) (e : X ≃ₜ Y) (x : X) :
    (reflectionProd s t e).onSlice (levelHomeomorph s X x) = levelHomeomorph t Y (e x) :=
  Subtype.ext (Prod.ext (show t - (s - s) = t by ring) rfl)

theorem translationProd_injective (s t : ℝ) : Function.Injective (translationProd (X := X) (Y := Y) s t) := by
  intro e f h
  apply Homeomorph.ext
  intro x
  exact congrArg (fun q : Arrow (level s X) (level t Y) =>
    (q.onSlice (levelHomeomorph s X x)).val.2) h

theorem reflectionProd_injective (s t : ℝ) : Function.Injective (reflectionProd (X := X) (Y := Y) s t) := by
  intro e f h
  apply Homeomorph.ext
  intro x
  exact congrArg (fun q : Arrow (level s X) (level t Y) =>
    (q.onSlice (levelHomeomorph s X x)).val.2) h

end Wormholes.Spatial.Germ.Cylinder
