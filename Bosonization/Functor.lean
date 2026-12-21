module

public import Bosonization.Symmetry
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Transporting the auxiliary exchange through a tensor functor

In the target the grading operator on the image of X is the image of
the involution at X. Additivity and complex linearity therefore transport
its odd projector. This gives an equivalence of two exchange equations
without any hypothesis that the functor already preserves a symmetry.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace Bosonization

variable {K D : Type*} [Category* K] [Category* D]
  [Preadditive K] [Preadditive D] [Linear ℂ K] [Linear ℂ D]
  [MonoidalCategory D] (F : K ⥤ D)

def imageOdd (t : ∀ X : K, X ⟶ X) (X : K) : F.obj X ⟶ F.obj X :=
  (2 : ℂ)⁻¹ • (𝟙 (F.obj X) - F.map (t X))

def imageExchangeSign (t : ∀ X : K, X ⟶ X) (X Y : K) :
    F.obj X ⊗ F.obj Y ⟶ F.obj X ⊗ F.obj Y :=
  𝟙 _ - (2 : ℂ) • (imageOdd F t X ⊗ₘ imageOdd F t Y)

variable [F.Additive] [F.Linear ℂ] (t : ∀ X : K, X ⟶ X)

omit [MonoidalCategory D] in
theorem imageOdd_eq (X : K) : imageOdd F t X = F.map (oddPart t X) := by
  rw [imageOdd, oddPart, F.map_smul, F.map_sub, F.map_id]

end Bosonization

open Bosonization

namespace Wormholes.TensorPresentation

variable {K D : Type*} [Category* K] [Category* D]
  [Preadditive K] [Preadditive D] [Linear ℂ K] [Linear ℂ D]
  [MonoidalCategory D] (F : K ⥤ D) [F.Additive] [F.Linear ℂ] (t : ∀ X : K, X ⟶ X)

variable (T : TensorPresentation K) (M : @Functor.Monoidal K _ T.monoidal D _ _ F)
  {X Y : K} (z : T.obj X Y ⟶ T.obj X Y)
  (hz : z = 𝟙 _ - (2 : ℂ) • T.map (oddPart t X) (oddPart t Y))

include hz in
theorem imageExchangeSign_comp :
    letI : MonoidalCategory K := T.monoidal
    letI := M
    imageExchangeSign F t X Y ≫ μ F X Y = μ F X Y ≫ F.map z := by
  let : MonoidalCategory K := T.monoidal
  let : F.Monoidal := M
  have hz' : z = 𝟙 (X ⊗ Y) - (2 : ℂ) • (oddPart t X ⊗ₘ oddPart t Y) := hz
  rw [hz', imageExchangeSign, imageOdd_eq, imageOdd_eq, Preadditive.sub_comp, Linear.smul_comp,
    Category.id_comp, μ_natural, F.map_sub, F.map_smul, F.map_id, Preadditive.comp_sub,
    Category.comp_id, Linear.comp_smul]

include hz M in
theorem imageExchangeSign_square (zz : z ≫ z = 𝟙 _) :
    imageExchangeSign F t X Y ≫ imageExchangeSign F t X Y = 𝟙 _ := by
  let : MonoidalCategory K := T.monoidal
  let : F.Monoidal := M
  have hz' := imageExchangeSign_comp F t T M z hz
  have hzz : z ≫ z = 𝟙 (X ⊗ Y) := zz
  apply (cancel_mono (μ F X Y)).mp
  rw [Category.assoc, hz', ← Category.assoc, hz', Category.assoc, ← F.map_comp,
    hzz, F.map_id, Category.comp_id, Category.id_comp]

include hz in
theorem exchange_iff_image_sign (zz : z ≫ z = 𝟙 _)
    (s s₀ : T.obj X Y ⟶ T.obj Y X) (hs : s = z ≫ s₀)
    (r : F.obj X ⊗ F.obj Y ⟶ F.obj Y ⊗ F.obj X) :
    letI : MonoidalCategory K := T.monoidal
    letI := M
    μ F X Y ≫ F.map s₀ = r ≫ μ F Y X ↔
      μ F X Y ≫ F.map s = imageExchangeSign F t X Y ≫ r ≫ μ F Y X := by
  let : MonoidalCategory K := T.monoidal
  let : F.Monoidal := M
  have hz' := imageExchangeSign_comp F t T M z hz
  have hsq := imageExchangeSign_square F t T M z hz zz
  have : IsIso (imageExchangeSign F t X Y) := ⟨_, hsq, hsq⟩
  rw [hs, F.map_comp, ← Category.assoc, ← hz', Category.assoc, cancel_epi]

end Wormholes.TensorPresentation

namespace Bosonization.TensorPresentation

export Wormholes.TensorPresentation (imageExchangeSign_comp imageExchangeSign_square
  exchange_iff_image_sign)

end Bosonization.TensorPresentation
