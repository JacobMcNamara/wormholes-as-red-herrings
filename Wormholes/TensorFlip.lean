module

public import Wormholes.TensorSpace
public import Wormholes.ChangeEvaluation

/-!
# Evaluation after exchanging tensor factors

The swap isomorphisms carry elementary tensor diagrams to the reversed
tensor diagrams. This extends to their spans and identifies evaluation
after exchanging the two matrix indices. Only naturality and unitarity
of each swap are used, with no inverse law relating the two swaps.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}

open CategoryTheory Matrix
open scoped Kronecker Classical

namespace MorphismDiagrams

variable {boundaryOps : BoundaryOps kets} {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ i, Fintype (E i)] [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  (diagrams₁ : MorphismDiagrams X E x) (symmetricLaws : boundaryOps.SymmetricLaws) (diagrams₂ :
    MorphismDiagrams Y B y)

/-- Flipping coordinates and conjugating by swaps preserves tensor diagrams. -/
theorem tensor_flip_mem (i j : ι) (a b : κ)
    (p : MatrixMorphismPair (symmetricLaws.prod (X j) (Y b)) (symmetricLaws.prod (X i) (Y a)) (E j × B b)
      (E i × B a))
    (hp : p ∈ (diagrams₁.tensor symmetricLaws diagrams₂).hom (i,a) (j,b)) :
    (p.1.submatrix Prod.swap Prod.swap,
      (symmetricLaws.swapIso (x j) (y b)).inv ≫ p.2 ≫ (symmetricLaws.swapIso (x i) (y a)).hom) ∈
      (diagrams₂.tensor symmetricLaws diagrams₁).hom (a,i) (b,j) := by
  rw [tensor_hom] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨p, hp, q, hq, rfl⟩ := hp
    have hm : (p.1 ⊗ₖ q.1).submatrix Prod.swap Prod.swap = q.1 ⊗ₖ p.1 := by
      ext u v
      simp [mul_comm]
    have hs : (symmetricLaws.swapIso (x j) (y b)).inv ≫ symmetricLaws.tensorMap p.2 q.2 ≫
        (symmetricLaws.swapIso (x i) (y a)).hom = symmetricLaws.tensorMap q.2 p.2 := by
      rw [symmetricLaws.swapIso_natural (x j) (y b) (x i) (y a), Iso.inv_hom_id_assoc]
    change ((p.1 ⊗ₖ q.1).submatrix Prod.swap Prod.swap,
      (symmetricLaws.swapIso (x j) (y b)).inv ≫ symmetricLaws.tensorMap p.2 q.2 ≫
        (symmetricLaws.swapIso (x i) (y a)).hom) ∈ _
    rw [hm, hs]
    exact diagrams₂.tensor_mem symmetricLaws diagrams₁ (i := (a,i)) (j := (b,j)) q p hq hp
  | zero =>
    simp only [Prod.fst_zero, Prod.snd_zero, Matrix.submatrix_zero,
      Pi.zero_apply, Limits.comp_zero, Limits.zero_comp]
    exact ((diagrams₂.tensor symmetricLaws diagrams₁).hom (a,i) (b,j)).zero_mem
  | add p q _ _ hp hq =>
    simpa [Matrix.submatrix_add, Preadditive.add_comp, Preadditive.comp_add] using
      ((diagrams₂.tensor symmetricLaws diagrams₁).hom (a,i) (b,j)).add_mem hp hq
  | smul c p _ hp =>
    simpa [Matrix.submatrix_smul, Linear.smul_comp, Linear.comp_smul] using
      ((diagrams₂.tensor symmetricLaws diagrams₁).hom (a,i) (b,j)).smul_mem c hp

/-- The inverse transport uses the inverse of the same swap isomorphisms. -/
theorem tensor_unflip_mem (i j : ι) (a b : κ)
    (p : MatrixMorphismPair (symmetricLaws.prod (Y b) (X j)) (symmetricLaws.prod (Y a) (X i)) (B b × E j)
      (B a × E i))
    (hp : p ∈ (diagrams₂.tensor symmetricLaws diagrams₁).hom (a,i) (b,j)) :
    (p.1.submatrix Prod.swap Prod.swap,
      (symmetricLaws.swapIso (x j) (y b)).hom ≫ p.2 ≫ (symmetricLaws.swapIso (x i) (y a)).inv) ∈
      (diagrams₁.tensor symmetricLaws diagrams₂).hom (i,a) (j,b) := by
  rw [tensor_hom] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨p, hp, q, hq, rfl⟩ := hp
    have hm : (p.1 ⊗ₖ q.1).submatrix Prod.swap Prod.swap = q.1 ⊗ₖ p.1 := by
      ext u v
      simp [mul_comm]
    have hs : (symmetricLaws.swapIso (x j) (y b)).hom ≫ symmetricLaws.tensorMap p.2 q.2 ≫
        (symmetricLaws.swapIso (x i) (y a)).inv = symmetricLaws.tensorMap q.2 p.2 := by
      rw [← Category.assoc, ← symmetricLaws.swapIso_natural (x j) (y b) (x i) (y a),
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change ((p.1 ⊗ₖ q.1).submatrix Prod.swap Prod.swap,
      (symmetricLaws.swapIso (x j) (y b)).hom ≫ symmetricLaws.tensorMap p.2 q.2 ≫
        (symmetricLaws.swapIso (x i) (y a)).inv) ∈ _
    rw [hm, hs]
    exact diagrams₁.tensor_mem symmetricLaws diagrams₂ (i := (i,a)) (j := (j,b)) q p hq hp
  | zero =>
    simp only [Prod.fst_zero, Prod.snd_zero, Matrix.submatrix_zero,
      Pi.zero_apply, Limits.comp_zero, Limits.zero_comp]
    exact ((diagrams₁.tensor symmetricLaws diagrams₂).hom (i,a) (j,b)).zero_mem
  | add p q _ _ hp hq =>
    simpa [Matrix.submatrix_add, Preadditive.add_comp, Preadditive.comp_add] using
      ((diagrams₁.tensor symmetricLaws diagrams₂).hom (i,a) (j,b)).add_mem hp hq
  | smul c p _ hp =>
    simpa [Matrix.submatrix_smul, Linear.smul_comp, Linear.comp_smul] using
      ((diagrams₁.tensor symmetricLaws diagrams₂).hom (i,a) (j,b)).smul_mem c hp

/-- Tensor diagrams are exactly the swapped diagrams of the reversed system. -/
theorem tensor_flip_mem_iff (i j : ι) (a b : κ)
    (p : MatrixMorphismPair (symmetricLaws.prod (X j) (Y b)) (symmetricLaws.prod (X i) (Y a)) (E j × B b)
      (E i × B a)) :
    p ∈ (diagrams₁.tensor symmetricLaws diagrams₂).hom (i,a) (j,b) ↔
      (p.1.submatrix Prod.swap Prod.swap,
        (symmetricLaws.swapIso (x j) (y b)).inv ≫ p.2 ≫ (symmetricLaws.swapIso (x i) (y a)).hom) ∈
        (diagrams₂.tensor symmetricLaws diagrams₁).hom (a,i) (b,j) := by
  constructor
  · exact diagrams₁.tensor_flip_mem symmetricLaws diagrams₂ i j a b p
  · intro hp
    have he := diagrams₁.tensor_unflip_mem symmetricLaws diagrams₂ i j a b _ hp
    have hm : (p.1.submatrix Prod.swap Prod.swap).submatrix Prod.swap Prod.swap = p.1 := by
      ext u v
      rfl
    rw [hm] at he
    simpa only [Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id, Prod.eta] using he

variable {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
  (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ p : ι × κ, sectors.Resolution (symmetricLaws.prod (X p.1) (Y p.2)))
  (T' : ∀ p : κ × ι, sectors.Resolution (symmetricLaws.prod (Y p.1) (X p.2)))

/-- Evaluation is compatible with exchanging tensor factors, for arbitrary
resolutions on both systems. -/
theorem tensor_eval_flip (i j : ι) (a b : κ)
    (f : symmetricLaws.prod (X j) (Y b) ⟶ symmetricLaws.prod (X i) (Y a)) :
    (diagrams₁.tensor symmetricLaws diagrams₂).eval cylinders hi T (i,a) (j,b) f =
      ((diagrams₂.tensor symmetricLaws diagrams₁).eval cylinders hi T' (a,i) (b,j)
        ((symmetricLaws.swapIso (x j) (y b)).inv ≫ f ≫ (symmetricLaws.swapIso (x i) (y a)).hom)).submatrix
        Prod.swap Prod.swap := by
  let diagrams₁' : MorphismDiagrams (fun p : ι × κ => symmetricLaws.prod (X p.1) (Y p.2))
      (fun p => E p.1 × B p.2) (fun p => symmetricLaws.prodHSProjector (x p.1) (y p.2)) :=
    (diagrams₂.tensor symmetricLaws diagrams₁).change cylinders Prod.swap (fun p => Equiv.prodComm (E p.1)
      (B p.2))
      (fun p => symmetricLaws.prodHSProjector (x p.1) (y p.2))
      (fun p => symmetricLaws.swapIso (x p.1) (y p.2)) (fun p => symmetricLaws.swapIso_unitary (x p.1) (y p.2))
  have hh : (diagrams₁.tensor symmetricLaws diagrams₂).hom (i,a) (j,b) = diagrams₁'.hom (i,a) (j,b) := by
    ext p
    exact diagrams₁.tensor_flip_mem_iff symmetricLaws diagrams₂ i j a b p
  have he := (diagrams₂.tensor symmetricLaws diagrams₁).eval_change cylinders Prod.swap
    (fun p => Equiv.prodComm (E p.1) (B p.2))
    (fun p => symmetricLaws.prodHSProjector (x p.1) (y p.2))
    (fun p => symmetricLaws.swapIso (x p.1) (y p.2)) (fun p => symmetricLaws.swapIso_unitary (x p.1) (y p.2))
    hi T' T (i,a) (j,b) f
  change diagrams₁'.eval cylinders hi T (i,a) (j,b) f = _ at he
  trans diagrams₁'.eval cylinders hi T (i,a) (j,b) f
  · apply ((diagrams₁.tensor symmetricLaws diagrams₂).evaluates cylinders hi T (i,a) (j,b) f).unique
    rw [hh]
    exact diagrams₁'.evaluates cylinders hi T (i,a) (j,b) f
  · simpa only [Prod.swap_prod_mk, Equiv.coe_prodComm] using he

end MorphismDiagrams
end Wormholes.TracePairingData
