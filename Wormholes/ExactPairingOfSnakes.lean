module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Exact pairings from the two conjugate equations

The source equations include the two unitors in each composite. Cancelling
these isomorphisms gives the triangle identities in Mathlib's convention.
The pairing has precisely the supplied coevaluation and evaluation.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Wormholes

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}
  (b : 𝟙_ C ⟶ Y ⊗ X) (e : X ⊗ Y ⟶ 𝟙_ C)
  (hs : (ρ_ X).inv ≫ X ◁ b ≫ (α_ X Y X).inv ≫ e ▷ X ≫ (λ_ X).hom = 𝟙 X)
  (hd : (λ_ Y).inv ≫ b ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ e ≫ (ρ_ Y).hom = 𝟙 Y)

/-- The two snake identities exhibit `Y` as a left dual of `X`. -/
@[instance_reducible] def exactPairingOfSnakes : ExactPairing Y X where
  coevaluation' := b
  evaluation' := e
  coevaluation_evaluation' := by
    apply (cancel_epi (ρ_ X).inv).mp
    apply (cancel_mono (λ_ X).hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hs
  evaluation_coevaluation' := by
    apply (cancel_epi (λ_ Y).inv).mp
    apply (cancel_mono (ρ_ Y).hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hd

theorem exactPairingOfSnakes_coevaluation :
    @ExactPairing.coevaluation C _ _ Y X (exactPairingOfSnakes b e hs hd) = b := rfl

theorem exactPairingOfSnakes_evaluation :
    @ExactPairing.evaluation C _ _ Y X (exactPairingOfSnakes b e hs hd) = e := rfl

end Wormholes
