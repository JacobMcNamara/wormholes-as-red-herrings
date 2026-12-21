module

public import Wormholes.SectorRepresentatives

/-!
# Matrix coefficients between representatives of μ-sectors

For f ∶ μ → ν the coefficient is zero if the representatives are
different, and otherwise is the unique scalar c with f = c id_μ.
This is the form of Schur’s lemma used in (7.53).
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.SectorRepresentatives

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup)
  {i j k : sectors.Index}

/-- The Schur coefficient, with zero assigned to different labels. -/
def scalar (f : sectors.rep i ⟶ sectors.rep j) : ℂ := by
  classical
  by_cases h : i = j
  · subst j
    exact (ProjectorImage.scalar_end cylinders (sectors.minimal i) f).choose
  · exact 0

/-- Reconstruct an endomorphism from its coefficient. -/
theorem scalar_same (f : sectors.rep i ⟶ sectors.rep i) : f = sectors.scalar cylinders f • 𝟙 (sectors.rep
    i) := by
  classical
  simpa [scalar] using
    (ProjectorImage.scalar_end cylinders (sectors.minimal i) f).choose_spec

/-- Coefficients between distinct labels vanish. -/
theorem scalar_ne (h : i ≠ j) (f : sectors.rep i ⟶ sectors.rep j) : sectors.scalar cylinders f = 0 := by
  classical
  simp only [scalar, dite_eq_right h]

theorem rep_id_ne_zero (i : sectors.Index) : (𝟙 (sectors.rep i) : sectors.rep i ⟶ sectors.rep i) ≠ 0 := by
  intro h
  exact (sectors.minimal i).2.1 (congrArg (fun f : sectors.rep i ⟶ sectors.rep i => f.val) h)

/-- Uniqueness of the scalar in Schur reconstruction. -/
theorem scalar_eq (f : sectors.rep i ⟶ sectors.rep i) (c : ℂ)
    (hc : f = c • 𝟙 (sectors.rep i)) : sectors.scalar cylinders f = c :=
  smul_left_injective ℂ (sectors.rep_id_ne_zero i) ((sectors.scalar_same cylinders f).symm.trans hc)

@[simp]
theorem scalar_id (i : sectors.Index) : sectors.scalar cylinders (𝟙 (sectors.rep i)) = 1 :=
  sectors.scalar_eq cylinders _ 1 (one_smul ℂ _).symm

@[simp]
theorem scalar_zero (i j : sectors.Index) : sectors.scalar cylinders (0 : sectors.rep i ⟶ sectors.rep j) =
    0 := by
  by_cases h : i = j
  · subst j
    exact sectors.scalar_eq cylinders _ 0 (zero_smul ℂ _).symm
  · exact sectors.scalar_ne cylinders h 0

theorem scalar_add (f g : sectors.rep i ⟶ sectors.rep j) :
    sectors.scalar cylinders (f + g) = sectors.scalar cylinders f + sectors.scalar cylinders g := by
  by_cases h : i = j
  · subst j
    apply sectors.scalar_eq cylinders
    rw [add_smul, ← sectors.scalar_same cylinders f, ← sectors.scalar_same cylinders g]
  · simp only [sectors.scalar_ne cylinders h, add_zero]

theorem scalar_smul (c : ℂ) (f : sectors.rep i ⟶ sectors.rep j) :
    sectors.scalar cylinders (c • f) = c * sectors.scalar cylinders f := by
  by_cases h : i = j
  · subst j
    apply sectors.scalar_eq cylinders
    rw [mul_smul, ← sectors.scalar_same cylinders f]
  · simp only [sectors.scalar_ne cylinders h, mul_zero]

theorem scalar_sum {α : Type*} (s : Finset α) (f : α → (sectors.rep i ⟶ sectors.rep j)) :
    sectors.scalar cylinders (∑ a ∈ s, f a) = ∑ a ∈ s, sectors.scalar cylinders (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, sectors.scalar_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, sectors.scalar_add, ih, Finset.sum_insert ha]

/-- Composition multiplies Schur coefficients. -/
theorem scalar_comp (f : sectors.rep i ⟶ sectors.rep j) (g : sectors.rep j ⟶ sectors.rep k) :
    sectors.scalar cylinders (f ≫ g) = sectors.scalar cylinders f * sectors.scalar cylinders g := by
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      apply sectors.scalar_eq cylinders
      calc
        _ = (sectors.scalar cylinders f • 𝟙 (sectors.rep i)) ≫ (sectors.scalar cylinders g • 𝟙
          (sectors.rep i)) :=
          congrArg₂ (fun f g : sectors.rep i ⟶ sectors.rep i => f ≫ g)
            (sectors.scalar_same cylinders f) (sectors.scalar_same cylinders g)
        _ = _ := by
          simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
          rw [mul_comm]
    · simp only [sectors.separate i k hik g, Limits.comp_zero, sectors.scalar_zero, mul_zero]
  · simp only [sectors.separate i j hij f, Limits.zero_comp, sectors.scalar_zero, zero_mul]

/-- The dagger conjugates the coefficient. -/
theorem scalar_dagger (f : sectors.rep i ⟶ sectors.rep j) :
    sectors.scalar cylinders (imageDagger partitionFunction traceFolds f) = star (sectors.scalar cylinders
      f) := by
  by_cases h : i = j
  · subst j
    apply sectors.scalar_eq cylinders
    calc
      _ = imageDagger partitionFunction traceFolds (sectors.scalar cylinders f • 𝟙 (sectors.rep i)) :=
        congrArg (imageDagger partitionFunction traceFolds) (sectors.scalar_same cylinders f)
      _ = _ := by rw [imageDagger_smul, imageDagger_id]
  · rw [sectors.scalar_ne cylinders (Ne.symm h), sectors.scalar_ne cylinders h, star_zero]

end Wormholes.TracePairingData.SectorRepresentatives
