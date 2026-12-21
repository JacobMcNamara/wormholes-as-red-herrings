module

public import Wormholes.SectorDecompositionColumn

/-!
# Summing over the simple summands of X

Group the summands by isomorphism class μ and then by the basis
index in ℂ^{d_μ}. This expresses a sum over copies of μ in terms
of columns μ ⟶ X.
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
  {E : Type*} [AddCommGroup E] [Module ℂ E]
  (T : sectors.SectorDecomposition X)

/-- Group the summands by isomorphism class μ. -/
theorem sum_by_label (f : X ⟶ Y) (d : sectors.Index → ℕ)
    (a : ∀ p : T.Index, Fin (d (T.sectorIndex p)) → ℂ)
    (otherFamily : ∀ i, Fin (d i) → (sectors.rep i ⟶ Y) →ₗ[ℂ] E)
    (s : Finset sectors.Index) (hs : ∀ p, T.sectorIndex p ∈ s) :
    (∑ i ∈ s, ∑ z : Fin (d i),
      otherFamily i z (T.column i (fun p h => a p (Fin.cast (congrArg d h) z)) ≫ f)) =
      ∑ p, ∑ r, a p r • otherFamily (T.sectorIndex p) r (T.incl p ≫ f) := by
  have hexp (i : sectors.Index) (z : Fin (d i)) :
      otherFamily i z (T.column i (fun p h => a p (Fin.cast (congrArg d h) z)) ≫ f) =
        ∑ p, if h : i = T.sectorIndex p then
          a p (Fin.cast (congrArg d h) z) •
            otherFamily i z (eqToHom (congrArg sectors.rep h) ≫ T.incl p ≫ f) else 0 := by
    unfold column
    rw [Preadditive.sum_comp, map_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : i = T.sectorIndex p
    · rw [dite_eq_left h, dite_eq_left h, Linear.smul_comp, map_smul, Category.assoc]
    · simp only [dite_eq_right h, Limits.zero_comp, map_zero]
  simp_rw [hexp]
  calc
    _ = ∑ i ∈ s, ∑ p, ∑ z : Fin (d i), if h : i = T.sectorIndex p then
          a p (Fin.cast (congrArg d h) z) •
            otherFamily i z (eqToHom (congrArg sectors.rep h) ≫ T.incl p ≫ f) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ p, ∑ i ∈ s, ∑ z : Fin (d i), if h : i = T.sectorIndex p then
          a p (Fin.cast (congrArg d h) z) •
            otherFamily i z (eqToHom (congrArg sectors.rep h) ≫ T.incl p ≫ f) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_eq_single_of_mem (T.sectorIndex p) (hs p)]
      · simp only [dite_true, eqToHom_refl, Category.id_comp, Fin.cast_refl, id_eq]
      · intro i _ hip
        simp only [dite_eq_right hip, Finset.sum_const_zero]

/-- The identity for each column implies the identity for the sum by linearity. -/
theorem sum_transport (_R : bordisms.CylinderSemigroup) (V : sectors.SectorDecomposition Y) (f : X ⟶ Y) (e : ℂ)
    (d : sectors.Index → ℕ)
    (a : ∀ p : T.Index, Fin (d (T.sectorIndex p)) → ℂ)
    (b : ∀ q : V.Index, Fin (d (V.sectorIndex q)) → ℂ)
    (hc : ∀ i (z : Fin (d i)),
      T.column i (fun p h => a p (Fin.cast (congrArg d h) z)) ≫ f =
        e • V.column i (fun q h => b q (Fin.cast (congrArg d h) z)))
    (otherFamily : ∀ i, Fin (d i) → (sectors.rep i ⟶ Y) →ₗ[ℂ] E) :
    (∑ p, ∑ r, a p r • otherFamily (T.sectorIndex p) r (T.incl p ≫ f)) =
      e • (∑ q, ∑ r, b q r • otherFamily (V.sectorIndex q) r (V.incl q)) := by
  let s : Finset sectors.Index := Finset.univ.image T.sectorIndex ∪ Finset.univ.image V.sectorIndex
  have hsT (p : T.Index) : T.sectorIndex p ∈ s :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  have hsV (q : V.Index) : V.sectorIndex q ∈ s :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
  have hV := V.sum_by_label (𝟙 Y) d b otherFamily s hsV
  simp only [Category.comp_id] at hV
  calc
    _ = ∑ i ∈ s, ∑ z : Fin (d i),
        otherFamily i z (T.column i (fun p h => a p (Fin.cast (congrArg d h) z)) ≫ f) :=
      (T.sum_by_label f d a otherFamily s hsT).symm
    _ = ∑ i ∈ s, ∑ z : Fin (d i),
        e • otherFamily i z (V.column i (fun q h => b q (Fin.cast (congrArg d h) z))) := by
      simp only [hc, map_smul]
    _ = e • (∑ i ∈ s, ∑ z : Fin (d i),
        otherFamily i z (V.column i (fun q h => b q (Fin.cast (congrArg d h) z)))) := by
      simp only [Finset.smul_sum]
    _ = _ := congrArg (fun x : E => e • x) hV

end Wormholes.TracePairingData.SectorRepresentatives.SectorDecomposition
