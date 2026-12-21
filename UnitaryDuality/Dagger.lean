module

public import UnitaryDuality.Comparison
public import UnitaryDuality.TensorPairing
public import TauCeti.CategoryTheory.Dagger.Basic

/-!
# Unitary comparison of adjoint pairings

A dagger on a monoidal category need not preserve tensors or make the
structural isomorphisms unitary. Each result below takes the compatibility
conditions it uses. Unitarity of a chosen comparison is a separate hypothesis.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace UnitaryDuality

variable {K : Type*} [Category* K] [MonoidalCategory K] [DaggerCategory K]
  {A B C D E : K}
  (tensor : ∀ {W X Y Z : K} (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)
  (left : ∀ X : K, IsUnitary (λ_ X).hom)
  (right : ∀ X : K, IsUnitary (ρ_ X).hom)
  (assoc : ∀ X Y Z : K, IsUnitary (α_ X Y Z).hom)

include assoc in
/-- The dagger of the inverse associator is the forward associator. -/
theorem assoc_inv (A B C : K) : dagger (α_ A B C).inv = (α_ A B C).hom := by
  rw [← (α_ A B C).dagger_hom_eq_inv_of_isUnitary (assoc A B C), dagger_dagger]

include tensor left assoc in
/-- The adjoint coevaluation relation is preserved when forming the reversed tensor pairing. -/
theorem tensor_adjoint (p : ExactPairing A B) (q : ExactPairing C D)
    (p' : ExactPairing B A) (q' : ExactPairing D C)
    (hp : dagger p.evaluation' = p'.coevaluation') (hq : dagger q.evaluation' = q'.coevaluation') :
    dagger (@ExactPairing.tensor K _ _ A C B D p q).evaluation' =
      (@ExactPairing.tensor K _ _ D B C A q' p').coevaluation' := by
  rw [tensorPairing_ev, tensorPairing_coev]
  simp only [dagger_comp, tensor, dagger_id, assoc_inv assoc,
    (α_ D B (A ⊗ C)).dagger_hom_eq_inv_of_isUnitary (assoc _ _ _),
    (λ_ C).dagger_hom_eq_inv_of_isUnitary (left C), hp, hq]
  monoidal

include tensor in
/-- A unitary comparison of right duals also compares the adjoint left pairings. -/
theorem dualIso_eq (p : ExactPairing A B) (q : ExactPairing A E)
    (p' : ExactPairing B A) (q' : ExactPairing E A)
    (hp : dagger p.evaluation' = p'.coevaluation') (hq : dagger q.evaluation' = q'.coevaluation')
    (hu : IsUnitary (rightDualIso p q).hom) :
    rightDualIso p q = leftDualIso p' q' := by
  apply Iso.ext
  apply cancel_left_coev p'
  rw [leftDualIso_coev, ← hp, ← hq, ← rightDualIso_ev p q, dagger_comp, tensor, dagger_id,
    ← (rightDualIso p q).dagger_hom_eq_inv_of_isUnitary hu, dagger_dagger]

include right in
/-- The canonical self-pairing of the unit is adjoint when the right unitor is unitary. -/
theorem unit_adjoint :
    dagger (exactPairingUnit (C := K)).evaluation' = (exactPairingUnit (C := K)).coevaluation' :=
  (ρ_ (𝟙_ K)).dagger_hom_eq_inv_of_isUnitary (right _)

include tensor left assoc in
/-- Agreement of the tensor comparisons for the two adjoint dualities. -/
theorem dualTensor_eq {V : K} (p : ExactPairing A B) (q : ExactPairing C D)
    (r : ExactPairing (A ⊗ C) V)
    (p' : ExactPairing B A) (q' : ExactPairing D C) (r' : ExactPairing V (A ⊗ C))
    (hp : dagger p.evaluation' = p'.coevaluation') (hq : dagger q.evaluation' = q'.coevaluation')
    (hr : dagger r.evaluation' = r'.coevaluation')
    (hu : IsUnitary (rightDualIso r (@ExactPairing.tensor K _ _ A C B D p q)).hom) :
    rightDualIso r (@ExactPairing.tensor K _ _ A C B D p q) =
      leftDualIso r' (@ExactPairing.tensor K _ _ D B C A q' p') :=
  dualIso_eq tensor _ _ _ _ hr (tensor_adjoint tensor left assoc p q p' q' hp hq) hu

end UnitaryDuality
