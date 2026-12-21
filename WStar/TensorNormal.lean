module

public import WStar.NormalFunctor
public import WStar.CStarTensor

/-!
# Tensor products in W*-categories

Separate normality of the tensor product amounts to normality of
the two whiskering functors. We give the corresponding linear maps
for tensoring with an arbitrary fixed arrow.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace WStar

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y Z T : C}

theorem isUnitary_tensorHom [DaggerCategory C]
    (tensor : ∀ {A B D E : C} (f : A ⟶ B) (g : D ⟶ E), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)
    {f : X ⟶ Y} {g : Z ⟶ T} (hf : IsUnitary f) (hg : IsUnitary g) :
    IsUnitary (f ⊗ₘ g) := by
  rw [isUnitary_iff, tensor, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    hf.hom_dagger_id, hg.hom_dagger_id, hf.dagger_hom_id, hg.dagger_hom_id,
    id_tensorHom_id, id_tensorHom_id]
  exact ⟨rfl, rfl⟩

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

def tensorWith (X Y : C) (g : Z ⟶ T) : (X ⟶ Y) →ₗ[ℂ] (X ⊗ Z ⟶ Y ⊗ T) where
  toFun f := f ⊗ₘ g
  map_add' _ _ := MonoidalPreadditive.add_tensor _ _ _
  map_smul' _ _ := by simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, RingHom.id_apply]

def withTensor (Z T : C) (f : X ⟶ Y) : (Z ⟶ T) →ₗ[ℂ] (X ⊗ Z ⟶ Y ⊗ T) where
  toFun g := f ⊗ₘ g
  map_add' _ _ := MonoidalPreadditive.tensor_add _ _ _
  map_smul' _ _ := by simp only [tensorHom_def, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, RingHom.id_apply]

namespace Presentation

variable [∀ X Y : C, Norm (X ⟶ Y)] {preduals : Presentation C}

/-- Separate weak-star continuity with respect to a specified predual. -/
structure TensorNormal (preduals : Presentation C) : Prop where
  left : ∀ X, preduals.Normal preduals (tensorLeft X)
  right : ∀ X, preduals.Normal preduals (tensorRight X)

namespace TensorNormal

variable (h : preduals.TensorNormal)
include h

theorem tensorWith (X Y : C) (g : Z ⟶ T) :
    (preduals.hom X Y).Normal (preduals.hom (X ⊗ Z) (Y ⊗ T)) (WStar.tensorWith X Y g) := by
  change (preduals.hom X Y).Normal _ (fun f => f ⊗ₘ g)
  simp only [tensorHom_def]
  exact (preduals.postcomp (Y ◁ g)).comp (h.right Z X Y)

theorem withTensor (Z T : C) (f : X ⟶ Y) :
    (preduals.hom Z T).Normal (preduals.hom (X ⊗ Z) (Y ⊗ T)) (WStar.withTensor Z T f) := by
  change (preduals.hom Z T).Normal _ (fun g => f ⊗ₘ g)
  simp only [tensorHom_def]
  exact (preduals.precomp (f ▷ Z)).comp (h.left Y Z T)

end TensorNormal
end Presentation
end WStar
