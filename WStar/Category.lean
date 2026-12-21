module

public import TauCeti.Analysis.CStarAlgebra.Category.Basic
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# W*-categories and their endomorphism algebras

Following the Banach predual definition, require a C*-category and the
existence of an isometric predual on each hom space. The linear equivalence
and its norm formula are stated separately so that a concrete hom space can
keep its own metric. This property makes no choice of weak-star topology.
-/

public section

open CategoryTheory TauCeti

universe v u

namespace WStar

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]

/-- A C*-category whose morphism spaces are isometric dual Banach spaces.
As in Mathlib's `WStarAlgebra`, preduals live in the universe of the homs. -/
class WStarCategory : Prop where
  /-- Pointwise existence, with no preferred choice of predual. -/
  exists_predual (X Y : C) :
    ∃ (E : Type v) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E)
      (e : (X ⟶ Y) ≃ₗ[ℂ] StrongDual ℂ E), ∀ f, ‖e f‖ = ‖f‖

variable {C} [WStarCategory C]

/-- The endomorphism algebras are W*-algebras in the sense of Mathlib.
The final involution converts a linear dual identification into the
conjugate-linear identification used by `WStarAlgebra`. -/
theorem WStarCategory.endWStarAlgebra (X : C) : WStarAlgebra (End X) := by
  obtain ⟨E, hE, hℂ, hcomplete, e, he⟩ := WStarCategory.exists_predual X X
  let j : End X ≃ₗᵢ[ℂ] StrongDual ℂ E :=
    { toLinearEquiv := End.linearEquiv.trans e
      norm_map' := fun f => he f.asHom }
  exact ⟨E, hE, hℂ, hcomplete, ⟨j.symm.trans (starₗᵢ ℂ)⟩⟩

end WStar
