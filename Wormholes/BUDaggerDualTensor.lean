module

public import Wormholes.BUComparisonEquations
public import Wormholes.BULeftComparisonEquations
public import Wormholes.BUExpandPairTensor
import UnitaryDuality.Dagger

/-!
# Adjoint pairings and the two comparisons of duals

A unitary right comparison is also the left comparison whenever the
two left coevaluations are the adjoints of the corresponding right evaluations.
This condition is preserved by tensor products in reverse order.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace Wormholes

universe v u

variable {K : Type u} [Category.{v} K] [MonoidalCategory K]

structure MonoidalDaggerLaws (d : ∀ {A B : K}, (A ⟶ B) → (B ⟶ A)) : Prop where
  id (A : K) : d (𝟙 A) = 𝟙 A
  comp {A B C : K} (f : A ⟶ B) (g : B ⟶ C) : d (f ≫ g) = d g ≫ d f
  invol {A B : K} (f : A ⟶ B) : d (d f) = f
  tensor {A B C D : K} (f : A ⟶ B) (g : C ⟶ D) : d (f ⊗ₘ g) = d f ⊗ₘ d g
  left (A : K) : d (λ_ A).hom = (λ_ A).inv
  right (A : K) : d (ρ_ A).hom = (ρ_ A).inv
  assoc (A B C : K) : d (α_ A B C).hom = (α_ A B C).inv

namespace MonoidalDaggerLaws

variable {d : ∀ {A B : K}, (A ⟶ B) → (B ⟶ A)} (L : MonoidalDaggerLaws d)
  {A B C D E : K}

/-- Use the original dagger laws as Tau Ceti data without installing a global instance. -/
@[instance_reducible] private def toDaggerCategory : TauCeti.DaggerCategory K where
  dagger := d
  dagger_id := L.id
  dagger_comp := L.comp
  dagger_dagger := L.invol

include L

theorem assoc_inv (A B C : K) : d (α_ A B C).inv = (α_ A B C).hom := by
  let := L.toDaggerCategory
  exact UnitaryDuality.assoc_inv
    (fun X Y Z => (α_ X Y Z).isUnitary_hom_iff.mpr (L.assoc X Y Z)) A B C

theorem tensor_adjoint (p : ExactPairing A B) (q : ExactPairing C D)
    (p' : ExactPairing B A) (q' : ExactPairing D C)
    (hp : d p.evaluation' = p'.coevaluation') (hq : d q.evaluation' = q'.coevaluation') :
    d (@ExactPairing.tensor K _ _ A C B D p q).evaluation' =
      (@ExactPairing.tensor K _ _ D B C A q' p').coevaluation' := by
  let := L.toDaggerCategory
  exact UnitaryDuality.tensor_adjoint L.tensor
    (fun X => (λ_ X).isUnitary_hom_iff.mpr (L.left X))
    (fun X Y Z => (α_ X Y Z).isUnitary_hom_iff.mpr (L.assoc X Y Z)) p q p' q' hp hq

theorem dualIso_eq (p : ExactPairing A B) (q : ExactPairing A E)
    (p' : ExactPairing B A) (q' : ExactPairing E A)
    (hp : d p.evaluation' = p'.coevaluation') (hq : d q.evaluation' = q'.coevaluation')
    (hu : (rightDualIso p q).inv = d (rightDualIso p q).hom) :
    rightDualIso p q = leftDualIso p' q' := by
  let := L.toDaggerCategory
  exact UnitaryDuality.dualIso_eq L.tensor p q p' q' hp hq
    ((rightDualIso p q).isUnitary_hom_iff.mpr hu.symm)

theorem unit_adjoint :
    d (exactPairingUnit (C := K)).evaluation' =
      (exactPairingUnit (C := K)).coevaluation' := by
  let := L.toDaggerCategory
  exact UnitaryDuality.unit_adjoint (K := K)
    (fun X => (ρ_ X).isUnitary_hom_iff.mpr (L.right X))

theorem dualTensor_eq {V : K} (p : ExactPairing A B) (q : ExactPairing C D)
    (r : ExactPairing (A ⊗ C) V)
    (p' : ExactPairing B A) (q' : ExactPairing D C) (r' : ExactPairing V (A ⊗ C))
    (hp : d p.evaluation' = p'.coevaluation') (hq : d q.evaluation' = q'.coevaluation')
    (hr : d r.evaluation' = r'.coevaluation')
    (hu : let e := rightDualIso r (@ExactPairing.tensor K _ _ A C B D p q)
          e.inv = d e.hom) :
    rightDualIso r (@ExactPairing.tensor K _ _ A C B D p q) =
      leftDualIso r' (@ExactPairing.tensor K _ _ D B C A q' p') := by
  let := L.toDaggerCategory
  exact UnitaryDuality.dualTensor_eq L.tensor
    (fun X => (λ_ X).isUnitary_hom_iff.mpr (L.left X))
    (fun X Y Z => (α_ X Y Z).isUnitary_hom_iff.mpr (L.assoc X Y Z))
    p q r p' q' r' hp hq hr
    ((rightDualIso r (@ExactPairing.tensor K _ _ A C B D p q)).isUnitary_hom_iff.mpr hu.symm)

end MonoidalDaggerLaws

end Wormholes
