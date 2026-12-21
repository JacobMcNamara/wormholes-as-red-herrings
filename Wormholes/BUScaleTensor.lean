module

public import Wormholes.BUExpandPairTensor
public import Mathlib.Basic.Complex.Basic

/-!
# Scalars of tensor products of exact pairings

A relation between arrows and complex scalars can be propagated through
a tensor pairing whenever the coherence maps have scalar one and
tensoring with an identity preserves the scalar. The arguments for the
coevaluation and evaluation use the two different orders of the coherence maps.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace Wormholes

universe v u

variable {K : Type u} [Category.{v} K] [MonoidalCategory K]

/-- Closure properties of a scalar relation on arrows of a monoidal category. -/
structure ScaleLaws (S : ∀ {A B : K}, (A ⟶ B) → ℂ → Prop) : Prop where
  comp {A B C : K} {f : A ⟶ B} {g : B ⟶ C} {x y : ℂ} :
    S f x → S g y → S (f ≫ g) (x * y)
  tensor_id {A B : K} {f : A ⟶ B} {x : ℂ} (C : K) :
    S f x → S (f ⊗ₘ 𝟙 C) x
  id_tensor {A B : K} {f : A ⟶ B} {x : ℂ} (C : K) :
    S f x → S (𝟙 C ⊗ₘ f) x
  left_hom (A : K) : S (λ_ A).hom 1
  left_inv (A : K) : S (λ_ A).inv 1
  right_hom (A : K) : S (ρ_ A).hom 1
  right_inv (A : K) : S (ρ_ A).inv 1
  assoc_hom (A B C : K) : S (α_ A B C).hom 1
  assoc_inv (A B C : K) : S (α_ A B C).inv 1

namespace ScaleLaws

variable {S : ∀ {A B : K}, (A ⟶ B) → ℂ → Prop} (L : ScaleLaws S)
  {A B C D : K} (p : ExactPairing A B) (q : ExactPairing C D) {x y : ℂ}

include L

/-- The scalar of the nested coevaluation is the product of the two scalars. -/
theorem tensor_coev (hp : S p.coevaluation' x) (hq : S q.coevaluation' y) :
    S (@ExactPairing.tensor K _ _ A C B D p q).coevaluation' (x * y) := by
  rw [tensorPairing_coev]
  simpa only [mul_one, one_mul] using
    L.comp hp (L.comp (L.tensor_id B (L.right_inv A))
      (L.comp (L.tensor_id B (L.id_tensor A hq))
        (L.comp (L.tensor_id B (L.assoc_inv A C D)) (L.assoc_hom (A ⊗ C) D B))))

/-- The scalar of the nested evaluation is the product of the two scalars. -/
theorem tensor_ev (hp : S p.evaluation' x) (hq : S q.evaluation' y) :
    S (@ExactPairing.tensor K _ _ A C B D p q).evaluation' (x * y) := by
  rw [tensorPairing_ev]
  simpa only [one_mul] using
    L.comp (L.assoc_hom D B (A ⊗ C)) (L.comp (L.id_tensor D (L.assoc_inv B A C))
      (L.comp (L.id_tensor D (L.tensor_id C hp))
        (L.comp (L.id_tensor D (L.left_hom C)) hq)))

end ScaleLaws
end Wormholes
