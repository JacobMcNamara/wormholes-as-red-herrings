module

public import TauCeti.Analysis.CStarAlgebra.Compression

/-!
# Positivity in a jointly faithful family

Representations on ambient Hilbert spaces may take the identity to a proper
support projection. Positivity can still be checked one coordinate at a time,
even when none of the individual representations is faithful.
-/

public section

namespace WStar

variable {A ι : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {B : ι → Type*} [∀ i, NonUnitalCStarAlgebra (B i)]
  [∀ i, PartialOrder (B i)] [∀ i, StarOrderedRing (B i)]

/-- A jointly faithful family of possibly nonunital star homomorphisms
between C*-algebras reflects positivity. -/
theorem nonneg_iff_of_faithful_family (ρ : ∀ i, A →⋆ₙₐ[ℂ] B i)
    (hρ : ∀ x y : A, (∀ i, ρ i x = ρ i y) → x = y) (a : A) :
    0 ≤ a ↔ ∀ i, 0 ≤ ρ i a := by
  refine ⟨fun ha i => map_nonneg (ρ i) ha, fun h => ?_⟩
  have hsa : IsSelfAdjoint a :=
    hρ _ _ fun i => (map_star (ρ i) a).trans (h i).isSelfAdjoint.star_eq
  refine hsa.nonneg_of_star_mul_mul_eq_neg_imp_eq_zero fun b c he => hρ _ _ fun i => ?_
  have hi := congrArg (ρ i) he
  simp only [map_mul, map_star, map_neg] at hi
  have hle := neg_nonneg.mp (hi ▸ star_left_conjugate_nonneg (h i) (ρ i c))
  rw [map_zero]
  exact star_mul_self_eq_zero.mp (le_antisymm hle (star_mul_self_nonneg _))

end WStar
