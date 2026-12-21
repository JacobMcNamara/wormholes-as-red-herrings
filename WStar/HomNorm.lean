module

public import TauCeti.Analysis.CStarAlgebra.Category.Basic

/-!
# Hom spaces of an abstract C*-category

Open the scope `WStar.HomNorm` when the ambient category has no
preferred normed group structures of its own. These are the Banach
spaces supplied by Tau Ceti's C*-category axioms.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar.HomNorm

attribute [scoped instance] CStarCategory.normedAddCommGroup CStarCategory.normedSpace
  CStarCategory.completeSpace

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C] {X Y Z : C}

/-- Precomposition as a bounded linear map. -/
def precomp (f : X ⟶ Y) : (Y ⟶ Z) →L[ℂ] (X ⟶ Z) :=
  (Linear.leftComp ℂ Z f).mkContinuous ‖f‖ (CStarCategory.norm_comp_le f)

/-- Postcomposition as a bounded linear map. -/
def postcomp (g : Y ⟶ Z) : (X ⟶ Y) →L[ℂ] (X ⟶ Z) :=
  (Linear.rightComp ℂ X g).mkContinuous ‖g‖
    (fun f => (CStarCategory.norm_comp_le f g).trans_eq (mul_comm _ _))

/-- The conjugate-linear isometric equivalence on a pair of hom spaces. -/
def daggerIso (X Y : C) : (X ⟶ Y) ≃ₗᵢ⋆[ℂ] (Y ⟶ X) where
  toFun := dagger
  invFun := dagger
  left_inv := dagger_dagger
  right_inv := dagger_dagger
  map_add' := dagger_add
  map_smul' := dagger_smul
  norm_map' := CStarCategory.norm_dagger

end WStar.HomNorm
