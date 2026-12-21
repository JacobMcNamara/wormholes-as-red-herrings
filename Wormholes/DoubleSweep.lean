module

public import Wormholes.SweepDiagram
public import Wormholes.SweepIso
public import Wormholes.PowerEval
public import Wormholes.MorphismRange

/-!
# Evaluating a padded arrow between two letter sweeps

The formula holds for arbitrary input and output degrees. Off the
diagonal the power-family evaluation vanishes; on the diagonal its
padding law is the character-transfer padding law.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical

namespace Wormholes

private theorem firstFactorSwap_left_entry (e : ℂ) (d b n : ℕ) {C : Type*}
    (M : Matrix (PowerBasisIndex d (n + b + 1)) C ℂ)
    (u : PowerBasisIndex d b) (i : Fin d) (x : PowerBasisIndex d n) (c : C) :
    (firstFactorSwap e d b n * M) (wordAppend d b (n + 1) (u, Fin.cons i x)) c =
      e ^ b * M (Fin.cons i (wordAppend d b n (u, x))) c := by
  rw [← firstFactorPermutation_apply]
  simp only [Matrix.mul_apply, firstFactorSwap, (firstFactorPermutation d b n).injective.eq_iff,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem firstFactorSwap_right_entry (e : ℂ) (he : e ^ 2 = 1)
    (d a m : ℕ) {C : Type*} (M : Matrix C (PowerBasisIndex d (m + a + 1)) ℂ)
    (c : C) (v : PowerBasisIndex d a) (i : Fin d) (y : PowerBasisIndex d m) :
    (M * (firstFactorSwap e d a m)ᴴ) c (wordAppend d a (m + 1) (v, Fin.cons i y)) =
      M c (Fin.cons i (wordAppend d a m (v, y))) * e ^ a := by
  have hs : star e = e := by
    rcases sq_eq_one_iff.mp he with rfl | rfl <;> simp
  rw [← firstFactorPermutation_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, firstFactorSwap,
    (firstFactorPermutation d a m).injective.eq_iff, apply_ite star, star_pow, hs, star_zero,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem twoFactors_entry (e : ℂ) (he : e ^ 2 = 1) (d a b n m : ℕ)
    (M : Matrix (PowerBasisIndex d (n + b + 1)) (PowerBasisIndex d (m + a + 1)) ℂ)
    (u : PowerBasisIndex d b) (v : PowerBasisIndex d a) (i j : Fin d)
    (x : PowerBasisIndex d n) (y : PowerBasisIndex d m) :
    (firstFactorSwap e d b n * M * (firstFactorSwap e d a m)ᴴ)
      (wordAppend d b (n + 1) (u, Fin.cons i x))
      (wordAppend d a (m + 1) (v, Fin.cons j y)) =
      e ^ b * e ^ a * M (Fin.cons i (wordAppend d b n (u, x)))
        (Fin.cons j (wordAppend d a m (v, y))) := by
  rw [Matrix.mul_assoc, firstFactorSwap_left_entry, firstFactorSwap_right_entry e he]
  ring

namespace TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

namespace MorphismDiagrams

/-- Precomposition by a paired diagram multiplies evaluation on the right. -/
theorem eval_pre {ι : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {E : ι → Type*}
    [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}
    (diagrams : MorphismDiagrams X E x) (cylinders : bordisms.CylinderSemigroup) {sectors :
      SectorRepresentatives bordisms partitionFunction traceFolds}
    (hi : sectors.IntegralSectorDimensions cylinders) (T : ∀ i, sectors.Resolution (X i))
    {i j k : ι} (p : MatrixMorphismPair (X k) (X j) (E k) (E j))
    (hp : p ∈ diagrams.hom j k) (f : X j ⟶ X i) :
    diagrams.eval cylinders hi T i k (p.2 ≫ f) = diagrams.eval cylinders hi T i j f * p.1 := by
  simp only [eval, LinearMap.comp_apply, (T k).decomposition.operator_comp cylinders (T j).decomposition
    (T i).decomposition]
  exact (diagrams.matrix cylinders hi T).transfer_mul_right ((T j).decomposition.operator cylinders
    (T i).decomposition f)
    (p.1, (T k).decomposition.operator cylinders (T j).decomposition p.2)
    ((diagrams.matrix_mem_iff cylinders hi T j k _).mpr ⟨p, hp, rfl⟩)

end MorphismDiagrams

namespace BoundaryOps.SymmetricLaws

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} (symmetricLaws :
    boundaryOps.SymmetricLaws)
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (unitorLaws : boundaryOps.UnitorLaws)
    (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)

attribute [local irreducible] MorphismDiagrams.eval

/-- The family evaluation vanishes between distinct tensor degrees. -/
theorem powerFamily_eval_off (T : ∀ n, sectors.Resolution (symmetricLaws.powerObj sectors i n))
    (n m : ℕ) (hne : n ≠ m) (f : symmetricLaws.powerObj sectors i m ⟶ symmetricLaws.powerObj sectors i n) :
    (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).eval cylinders
      (symmetricLaws.integralSectorDimensions sectors) T n m f = 0 := by
  obtain ⟨g, hg⟩ := ((symmetricLaws.powerFamilyDiagrams sectors twistLaws i).evaluates cylinders
    (symmetricLaws.integralSectorDimensions sectors) T n m f).1
  rw [MorphismDiagrams.family_offDiag _ _ _ _ _ n m hne, Submodule.mem_bot] at hg
  exact congrArg Prod.fst hg

/-- On a fixed degree, family evaluation is the intrinsic character transfer. -/
theorem powerFamily_eval_diag (T : ∀ n, sectors.Resolution (symmetricLaws.powerObj sectors i n))
    (n : ℕ) (f : symmetricLaws.powerObj sectors i n ⟶ symmetricLaws.powerObj sectors i n) :
    (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).eval cylinders
      (symmetricLaws.integralSectorDimensions sectors) T n n f =
      symmetricLaws.powerEval sectors twistLaws i n f := by
  have he := (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).evaluates cylinders
    (symmetricLaws.integralSectorDimensions sectors) T n n f
  rw [MorphismDiagrams.family_diag] at he
  obtain ⟨g, hg⟩ := he.1
  symm
  apply symmetricLaws.actionTransfer_of_pair sectors (symmetricLaws.tracedPower sectors twistLaws i n)
    (symmetricLaws.powerResolution sectors i n)
    f g _ hg
  intro k
  let p : MatrixMorphismPair (symmetricLaws.powerObj sectors i n) (symmetricLaws.powerObj sectors i n)
      (PowerBasisIndex (sectors.d cylinders i) n) (PowerBasisIndex (sectors.d cylinders i) n) :=
    ((symmetricLaws.wordAction sectors twistLaws i n).mat k, (symmetricLaws.tracedPower sectors twistLaws i
      n).act k)
  have hp : p ∈ Submodule.span ℂ (symmetricLaws.tracedPower sectors twistLaws i n).pairs :=
    Submodule.subset_span ⟨k, rfl⟩
  exact (he.2 p hp).symm.trans
    (((symmetricLaws.tracedPower sectors twistLaws i n).gramMatch cylinders).span p hp (_, g) hg)

/-- Padding evaluation inserts a Kronecker delta, including off-diagonal degrees. -/
theorem powerFamily_eval_pad_entry (T : ∀ n, sectors.Resolution (symmetricLaws.powerObj sectors i n))
    (n m : ℕ) (f : symmetricLaws.powerObj sectors i m ⟶ symmetricLaws.powerObj sectors i n)
    (j k : Fin (sectors.d cylinders i)) (x : PowerBasisIndex (sectors.d cylinders i) n)
      (y : PowerBasisIndex (sectors.d cylinders i) m) :
    (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).eval cylinders
      (symmetricLaws.integralSectorDimensions sectors) T (n + 1) (m + 1)
      (symmetricLaws.tensorMap (𝟙 (sectors.rep i)) f) (Fin.cons j x) (Fin.cons k y) =
      if j = k then (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).eval cylinders
        (symmetricLaws.integralSectorDimensions sectors) T n m f x y
        else 0 := by
  by_cases hnm : n = m
  · subst m
    erw [symmetricLaws.powerFamily_eval_diag, symmetricLaws.powerFamily_eval_diag]
    exact symmetricLaws.powerEval_pad_entry sectors twistLaws i n f j k x y
  · erw [symmetricLaws.powerFamily_eval_off sectors twistLaws i T (n + 1) (m + 1) (by omega),
      symmetricLaws.powerFamily_eval_off sectors twistLaws i T n m hnm]
    simp

/-- Sweeping on both sides of a padded arrow gives the two crossing signs
and the shared-letter Kronecker delta, without a degree-equality assumption. -/
theorem doubleSweep_eval
    (h : symmetricLaws.HeadCoherence (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds) unitorLaws)
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B))
    (T : ∀ n, sectors.Resolution (symmetricLaws.powerObj sectors i n)) (a b n m : ℕ)
    (f : symmetricLaws.powerObj sectors i (m + a) ⟶ symmetricLaws.powerObj sectors i (n + b))
    (u₁ : PowerBasisIndex (sectors.d cylinders i) b) (v₁ : PowerBasisIndex (sectors.d cylinders i) a)
    (i₁ i₂ : Fin (sectors.d cylinders i)) (x : PowerBasisIndex (sectors.d cylinders i) n)
      (y : PowerBasisIndex (sectors.d cylinders i) m) :
    (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).eval cylinders
      (symmetricLaws.integralSectorDimensions sectors) T (n + 1 + b) (m + 1 + a)
      ((symmetricLaws.moveFirstFactorIso sectors unitorLaws i a m).inv ≫ symmetricLaws.tensorMap (𝟙
        (sectors.rep i)) f ≫
        (symmetricLaws.moveFirstFactorIso sectors unitorLaws i b n).hom)
      (wordAppend (sectors.d cylinders i) b (n + 1) (u₁, Fin.cons i₁ x))
      (wordAppend (sectors.d cylinders i) a (m + 1) (v₁, Fin.cons i₂ y)) =
      if i₁ = i₂ then symmetricLaws.sign twistLaws sectors i ^ b * symmetricLaws.sign twistLaws sectors i ^ a *
        (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).eval cylinders
          (symmetricLaws.integralSectorDimensions sectors) T (n + b) (m + a) f
          (wordAppend (sectors.d cylinders i) b n (u₁, x)) (wordAppend (sectors.d cylinders i) a m (v₁, y))
      else 0 := by
  let L := symmetricLaws.powerFamilyDiagrams sectors twistLaws i
  have ha := symmetricLaws.powerFamily_moveFirstFactor sectors unitorLaws twistLaws i h hi a m
  have hb := symmetricLaws.powerFamily_moveFirstFactor sectors unitorLaws twistLaws i h hi b n
  erw [symmetricLaws.moveFirstFactorIso_inv, symmetricLaws.moveFirstFactorIso_hom, ← Category.assoc,
    L.eval_post cylinders (symmetricLaws.integralSectorDimensions sectors) T _ hb,
    L.eval_pre cylinders (symmetricLaws.integralSectorDimensions sectors) T _ (L.dagger _ ha)]
  dsimp only
  erw [← Matrix.mul_assoc, twoFactors_entry _ (symmetricLaws.sign_sq twistLaws sectors i),
    symmetricLaws.powerFamily_eval_pad_entry]
  simp only [mul_ite, mul_zero]

end BoundaryOps.SymmetricLaws
end TracePairingData
end Wormholes
