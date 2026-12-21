module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Tactic.Abel

/-!
# Parity projectors

The two spectral projectors of an involution are defined on every object of
a complex-linear category. Naturality uses only naturality of the original
family. The projection identities use only its pointwise square.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Bosonization

variable {K : Type*} [Category* K] [Preadditive K] [Linear ℂ K] (t : ∀ X : K, X ⟶ X)

/-- The projector onto the positive eigenspace of an involution. -/
def evenPart (X : K) : X ⟶ X := (2 : ℂ)⁻¹ • (𝟙 X + t X)

/-- The projector onto the negative eigenspace of an involution. -/
def oddPart (X : K) : X ⟶ X := (2 : ℂ)⁻¹ • (𝟙 X - t X)

theorem comp_evenPart {X Y : K} (f : X ⟶ Y) :
    f ≫ evenPart t Y = (2 : ℂ)⁻¹ • (f + (f ≫ t Y)) := by
  rw [evenPart, Linear.comp_smul, Preadditive.comp_add, Category.comp_id]

theorem comp_oddPart {X Y : K} (f : X ⟶ Y) :
    f ≫ oddPart t Y = (2 : ℂ)⁻¹ • (f - (f ≫ t Y)) := by
  rw [oddPart, Linear.comp_smul, Preadditive.comp_sub, Category.comp_id]

theorem evenPart_natural (ht : ∀ {A B : K} (f : A ⟶ B), f ≫ t B = t A ≫ f)
    {A B : K} (f : A ⟶ B) : f ≫ evenPart t B = evenPart t A ≫ f := by
  rw [comp_evenPart, ht, evenPart, Linear.smul_comp, Preadditive.add_comp, Category.id_comp]

theorem oddPart_natural (ht : ∀ {A B : K} (f : A ⟶ B), f ≫ t B = t A ≫ f)
    {A B : K} (f : A ⟶ B) : f ≫ oddPart t B = oddPart t A ≫ f := by
  rw [comp_oddPart, ht, oddPart, Linear.smul_comp, Preadditive.sub_comp, Category.id_comp]

private theorem half_double {V : Type*} [AddCommGroup V] [Module ℂ V] (x : V) :
    (2 : ℂ)⁻¹ • (x + x) = x := by
  rw [← two_smul ℂ x, ← mul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

theorem evenPart_add_oddPart (X : K) : evenPart t X + oddPart t X = 𝟙 X := by
  rw [evenPart, oddPart, ← smul_add,
    show (𝟙 X + t X) + (𝟙 X - t X) = 𝟙 X + 𝟙 X by abel, half_double]

theorem evenPart_sub_oddPart (X : K) : evenPart t X - oddPart t X = t X := by
  rw [evenPart, oddPart, ← smul_sub,
    show (𝟙 X + t X) - (𝟙 X - t X) = t X + t X by abel, half_double]

theorem evenPart_comp_involution (ht : ∀ X, t X ≫ t X = 𝟙 X) (X : K) :
    evenPart t X ≫ t X = evenPart t X := by
  rw [evenPart, Linear.smul_comp, Preadditive.add_comp, Category.id_comp, ht, add_comm]

theorem oddPart_comp_involution (ht : ∀ X, t X ≫ t X = 𝟙 X) (X : K) :
    oddPart t X ≫ t X = -oddPart t X := by
  rw [oddPart, Linear.smul_comp, Preadditive.sub_comp, Category.id_comp, ht, ← smul_neg, neg_sub]

theorem evenPart_idempotent (ht : ∀ X, t X ≫ t X = 𝟙 X) (X : K) :
    evenPart t X ≫ evenPart t X = evenPart t X := by
  rw [comp_evenPart, evenPart_comp_involution t ht, half_double]

theorem oddPart_idempotent (ht : ∀ X, t X ≫ t X = 𝟙 X) (X : K) :
    oddPart t X ≫ oddPart t X = oddPart t X := by
  rw [comp_oddPart, oddPart_comp_involution t ht, sub_neg_eq_add, half_double]

theorem evenPart_comp_oddPart (ht : ∀ X, t X ≫ t X = 𝟙 X) (X : K) :
    evenPart t X ≫ oddPart t X = 0 := by
  rw [comp_oddPart, evenPart_comp_involution t ht, sub_self, smul_zero]

theorem oddPart_comp_evenPart (ht : ∀ X, t X ≫ t X = 𝟙 X) (X : K) :
    oddPart t X ≫ evenPart t X = 0 := by
  rw [comp_evenPart, oddPart_comp_involution t ht, add_neg_cancel, smul_zero]

theorem evenPart_of_id (X : K) (h : t X = 𝟙 X) : evenPart t X = 𝟙 X := by
  rw [evenPart, h, half_double]

theorem oddPart_of_id (X : K) (h : t X = 𝟙 X) : oddPart t X = 0 := by
  rw [oddPart, h, sub_self, smul_zero]

theorem evenPart_of_neg_id (X : K) (h : t X = -𝟙 X) : evenPart t X = 0 := by
  rw [evenPart, h, add_neg_cancel, smul_zero]

theorem oddPart_of_neg_id (X : K) (h : t X = -𝟙 X) : oddPart t X = 𝟙 X := by
  rw [oddPart, h, sub_neg_eq_add, half_double]

end Bosonization
