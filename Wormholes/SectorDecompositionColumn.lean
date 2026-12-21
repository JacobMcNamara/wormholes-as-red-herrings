module

public import Wormholes.SectorDecomposition

/-!
# Morphisms μ ⟶ X for X ≅ ⨁ₚ μₚ

A morphism from a simple object μ is specified by one scalar for
each copy of μ in X. Composition with the projection onto that copy
recovers the scalar. Composition of morphisms is matrix multiplication.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.SectorRepresentatives.SectorDecomposition

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    {X Y : ProjectorImage bordisms partitionFunction traceFolds}
  (T : sectors.SectorDecomposition X) (cylinders : bordisms.CylinderSemigroup)

/-- The morphism μ ⟶ X with the prescribed coefficient on each copy of μ. -/
def column (i : sectors.Index) (v : ∀ p : T.Index, i = T.sectorIndex p → ℂ) : sectors.rep i ⟶ X :=
  ∑ p, if h : i = T.sectorIndex p then
    (v p h) • (eqToHom (congrArg sectors.rep h) ≫ T.incl p) else 0

/-- Projection onto a summand recovers its coefficient and the identification of the two representatives. -/
theorem column_retr (i : sectors.Index) (v : ∀ p : T.Index, i = T.sectorIndex p → ℂ)
    (p : T.Index) (h : i = T.sectorIndex p) :
    T.column i v ≫ T.retr p = v p h • eqToHom (congrArg sectors.rep h) := by
  unfold column
  rw [Preadditive.sum_comp, Finset.sum_eq_single p]
  · rw [dite_eq_left h, Linear.smul_comp, Category.assoc, T.incl_retr, Category.comp_id]
  · intro q _ hqp
    split_ifs with hq
    · rw [Linear.smul_comp, Category.assoc, T.incl_retr_zero q p hqp,
        Limits.comp_zero, smul_zero]
    · exact Limits.zero_comp
  · simp

theorem column_scalar (i : sectors.Index) (v : ∀ p : T.Index, i = T.sectorIndex p → ℂ)
    (p : T.Index) (h : i = T.sectorIndex p) :
    sectors.scalar cylinders (T.column i v ≫ T.retr p) = v p h := by
  rw [T.column_retr i v p h, sectors.scalar_smul]
  subst i
  simp only [eqToHom_refl, sectors.scalar_id, mul_one]

theorem column_scalar_ne (i : sectors.Index) (v : ∀ p : T.Index, i = T.sectorIndex p → ℂ)
    (p : T.Index) (h : i ≠ T.sectorIndex p) :
    sectors.scalar cylinders (T.column i v ≫ T.retr p) = 0 :=
  sectors.scalar_ne cylinders h _

/-- The coefficients determine the morphism, including when μ occurs more than once. -/
theorem hom_ext_scalar {i : sectors.Index} {f g : sectors.rep i ⟶ X}
    (he : ∀ p, i = T.sectorIndex p →
      sectors.scalar cylinders (f ≫ T.retr p) = sectors.scalar cylinders (g ≫ T.retr p)) : f = g := by
  have hcoords (p : T.Index) : f ≫ T.retr p = g ≫ T.retr p := by
    by_cases h : i = T.sectorIndex p
    · subst i
      calc
        _ = sectors.scalar cylinders (f ≫ T.retr p) • 𝟙 _ := sectors.scalar_same cylinders _
        _ = sectors.scalar cylinders (g ≫ T.retr p) • 𝟙 _ := congrArg (fun c : ℂ => c • 𝟙 _) (he p rfl)
        _ = _ := (sectors.scalar_same cylinders _).symm
    · exact (sectors.separate i (T.sectorIndex p) h _).trans (sectors.separate i (T.sectorIndex p) h _).symm
  calc
    f = f ≫ (∑ p, T.retr p ≫ T.incl p) := by rw [T.total_id, Category.comp_id]
    _ = ∑ p, (f ≫ T.retr p) ≫ T.incl p := by
      simp only [Preadditive.comp_sum, Category.assoc]
    _ = ∑ p, (g ≫ T.retr p) ≫ T.incl p := by simp only [hcoords]
    _ = g ≫ (∑ p, T.retr p ≫ T.incl p) := by
      simp only [Preadditive.comp_sum, Category.assoc]
    _ = g := by rw [T.total_id, Category.comp_id]

/-- Matrix multiplication against a column, with the label transports
removed from every nonzero scalar term. -/
theorem scalar_map_column (i : sectors.Index) (v : ∀ p : T.Index, i = T.sectorIndex p → ℂ)
    (f : X ⟶ Y) {j : sectors.Index} (b : Y ⟶ sectors.rep j) :
    sectors.scalar cylinders (T.column i v ≫ f ≫ b) =
      ∑ p, if h : i = T.sectorIndex p then
        v p h * sectors.scalar cylinders (T.incl p ≫ f ≫ b) else 0 := by
  unfold column
  rw [Preadditive.sum_comp, sectors.scalar_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : i = T.sectorIndex p
  · rw [dite_eq_left h, dite_eq_left h]
    subst i
    simp only [eqToHom_refl, Category.id_comp, Linear.smul_comp, sectors.scalar_smul]
  · rw [dite_eq_right h, dite_eq_right h, Limits.zero_comp, sectors.scalar_zero]

end Wormholes.TracePairingData.SectorRepresentatives.SectorDecomposition
