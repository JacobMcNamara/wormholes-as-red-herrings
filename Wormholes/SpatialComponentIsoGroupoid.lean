module

public import Wormholes.SpatialComponentIsoDetection

/-!
# Composition and inversion on component isomorphisms
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial

open CategoryTheory
open scoped Classical
universe w u v

variable {C : Type u}

namespace Boundary
variable [Category.{v} C] {A B D E : Boundary.{w} C}

private theorem componentIso_cancel (f : ComponentwiseIso A B) (i : A.Index) (j : B.Index)
    (h : f.indexEquiv i = j) (X : C) (p : X ≅ B.piece j) :
    (⟨f.indexEquiv i,X,(p ≪≫ (eqToIso (congrArg B.piece h.symm) ≪≫ (f.onPiece i).symm)) ≪≫
      f.onPiece i⟩ : B.ComponentIso) = ⟨j,X,p⟩ := by
  subst j
  simp

theorem carry_inverse (f : ComponentwiseIso A B) (x : B.ComponentIso) :
    carry (inverse f) x = (carry f).symm x := by
  apply (carry f).injective
  rw [Equiv.apply_symm_apply]
  rcases x with ⟨j,X,p⟩
  exact componentIso_cancel f _ _ (f.indexEquiv.apply_symm_apply j) X p

theorem inverse_comp (f : ComponentwiseIso A B) : comp (inverse f) f = ident A := by
  apply carry_injective
  ext x : 1
  rw [carry_comp,carry_inverse,Equiv.symm_apply_apply,carry_ident]

theorem comp_inverse (f : ComponentwiseIso A B) : comp f (inverse f) = ident B := by
  apply carry_injective
  ext x : 1
  rw [carry_comp,carry_inverse,Equiv.apply_symm_apply,carry_ident]

@[simp] theorem comp_ident (f : ComponentwiseIso A B) : comp f (ident A) = f := by
  apply carry_injective
  ext x : 1
  rw [carry_comp,carry_ident]

@[simp] theorem ident_comp (f : ComponentwiseIso A B) : comp (ident B) f = f := by
  apply carry_injective
  ext x : 1
  rw [carry_comp,carry_ident]

theorem comp_assoc (k : ComponentwiseIso D E) (g : ComponentwiseIso B D) (f : ComponentwiseIso A B) :
    comp (comp k g) f = comp k (comp g f) := by
  apply carry_injective
  ext x : 1
  simp only [carry_comp]

instance boundaryGroupoid : Groupoid (Boundary.{w} C) where
  Hom := ComponentwiseIso
  id := ident
  comp f g := comp g f
  inv := inverse
  id_comp f := comp_ident f
  comp_id f := ident_comp f
  assoc f g h := (comp_assoc h g f).symm
  inv_comp f := comp_inverse f
  comp_inv f := inverse_comp f

end Boundary

end Wormholes.Spatial
