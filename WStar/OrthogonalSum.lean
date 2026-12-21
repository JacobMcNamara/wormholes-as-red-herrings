module

public import TauCeti.CategoryTheory.Dagger.Basic

/-!
# Orthogonal sums in a preadditive dagger category

The inclusions are mutually orthogonal isometries and jointly detect
arrows out of the sum. This suffices for finite matrix calculus. No
infinite coproduct in the underlying ordinary category is required.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar

variable {C : Type*} [Category* C] [Preadditive C] [DaggerCategory C]
  {ι κ : Type*} {X : ι → C} {Y : κ → C} {S T : C}

/-- The defining relations for the inclusions of an orthogonal sum. -/
structure IsOrthogonalSum (u : ∀ i, X i ⟶ S) : Prop where
  isometry (i) : u i ≫ dagger (u i) = 𝟙 (X i)
  orthogonal {i j} : i ≠ j → u i ≫ dagger (u j) = 0
  hom_ext {Z : C} {f g : S ⟶ Z} : (∀ i, u i ≫ f = u i ≫ g) → f = g

/-- A finite sum of pairwise orthogonal projections is a projection. -/
theorem orthogonal_partial_projection [DaggerPreadditive C] (p : ι → (S ⟶ S))
    (hid : ∀ i, p i ≫ p i = p i) (hsa : ∀ i, dagger (p i) = p i)
    (ho : ∀ i j, i ≠ j → p i ≫ p j = 0) (s : Finset ι) :
    ((∑ i ∈ s, p i) ≫ ∑ i ∈ s, p i) = ∑ i ∈ s, p i ∧
      dagger (∑ i ∈ s, p i) = ∑ i ∈ s, p i := by
  classical
  constructor
  · rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem i hi, hid]
    intro j _ hji
    exact ho i j hji.symm
  · rw [← daggerAddEquiv_apply]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (daggerAddEquiv_apply _).trans (hsa i)

namespace IsOrthogonalSum

variable (u : ∀ i, X i ⟶ S) (v : ∀ j, Y j ⟶ T)

/-- Sum of the range projections on a finite set of indices. -/
def partialRange (s : Finset ι) : S ⟶ S :=
  ∑ i ∈ s, dagger (u i) ≫ u i

/-- The matrix of an arrow with respect to the two families. -/
def entry (f : S ⟶ T) (i : ι) (j : κ) : X i ⟶ Y j :=
  u i ≫ f ≫ dagger (v j)

/-- Extend a finite rectangle of arrows by zero on the other summands. -/
def finiteMatrix (a : ∀ i j, X i ⟶ Y j) (s : Finset ι) (t : Finset κ) : S ⟶ T :=
  ∑ i ∈ s, ∑ j ∈ t, dagger (u i) ≫ a i j ≫ v j

omit [Preadditive C] in
theorem entry_dagger (f : S ⟶ T) (i : ι) (j : κ) :
    entry v u (dagger f) j i = dagger (entry u v f i j) := by
  simp only [entry, dagger_comp, dagger_dagger, Category.assoc]

theorem finiteMatrix_entries (f : S ⟶ T) (s : Finset ι) (t : Finset κ) :
    finiteMatrix u v (entry u v f) s t = partialRange u s ≫ f ≫ partialRange v t := by
  rw [finiteMatrix, partialRange, partialRange, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [entry, Preadditive.comp_sum, Category.assoc]

variable {u v} (hu : IsOrthogonalSum u) (hv : IsOrthogonalSum v)

theorem partial_projection [DaggerPreadditive C] (hu : IsOrthogonalSum u) (s : Finset ι) :
    partialRange u s ≫ partialRange u s = partialRange u s ∧
    dagger (partialRange u s) = partialRange u s := by
  apply orthogonal_partial_projection (fun i => dagger (u i) ≫ u i)
  · intro i
    rw [Category.assoc, ← Category.assoc (u i), hu.isometry, Category.id_comp]
  · intro i
    rw [dagger_comp, dagger_dagger]
  · intro i j h
    rw [Category.assoc, ← Category.assoc (u i), hu.orthogonal h]
    simp

include hu in
theorem inclusion_finiteMatrix (v : ∀ j, Y j ⟶ T) (a : ∀ i j, X i ⟶ Y j)
    {s : Finset ι} (t : Finset κ) {i : ι} (hi : i ∈ s) :
    u i ≫ finiteMatrix u v a s t = ∑ j ∈ t, a i j ≫ v j := by
  classical
  rw [finiteMatrix, Preadditive.comp_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Category.assoc, hu.isometry, Category.id_comp]
  · intro k _ hki
    rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Category.assoc, hu.orthogonal hki.symm, Limits.zero_comp]

include hu hv

theorem entry_finiteMatrix (a : ∀ i j, X i ⟶ Y j) {s : Finset ι} {t : Finset κ}
    {i : ι} {j : κ} (hi : i ∈ s) (hj : j ∈ t) :
    entry u v (finiteMatrix u v a s t) i j = a i j := by
  classical
  rw [entry, ← Category.assoc, hu.inclusion_finiteMatrix v a t hi,
    Preadditive.sum_comp, Finset.sum_eq_single_of_mem j hj, Category.assoc,
    hv.isometry, Category.comp_id]
  intro k _ hkj
  rw [Category.assoc, hv.orthogonal hkj, Limits.comp_zero]

theorem entry_ext {f g : S ⟶ T} (h : ∀ i j, entry u v f i j = entry u v g i j) : f = g := by
  apply hu.hom_ext
  intro i
  apply (daggerEquiv (X i) T).injective
  simp only [daggerEquiv_apply]
  apply hv.hom_ext
  intro j
  have he := congrArg dagger (h i j)
  simp only [entry, dagger_comp, dagger_dagger, Category.assoc] at he ⊢
  exact he

end IsOrthogonalSum
end WStar
