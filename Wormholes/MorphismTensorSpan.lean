module

public import Wormholes.MorphismDiagrams

/-!
# Arrow diagrams from spanning generators

The adjoint and composition laws need only hold for the generators,
with values in the corresponding linear spans. Gram matching extends
to those spans by sesquilinearity.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData.MorphismDiagrams

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {ι : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {E : ι → Type*}
  [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}

/-- Build arrow diagrams from Gram-matched generators whose adjoints
and composites belong to the required generator spans. -/
def ofSpan
    (s : ∀ i j, Set (MatrixMorphismPair (X j) (X i) (E j) (E i)))
    (hgram : ∀ i j, GramMatch (x j) (s i j))
    (hid : ∀ i, ((1, 𝟙 (X i)) : MatrixMorphismPair (X i) (X i) (E i) (E i)) ∈
      Submodule.span ℂ (s i i))
    (hdag : ∀ {i j} (a : MatrixMorphismPair (X j) (X i) (E j) (E i)), a ∈ s i j →
      (a.1ᴴ, imageDagger partitionFunction traceFolds a.2) ∈ Submodule.span ℂ (s j i))
    (hcomp : ∀ {i j k} (a : MatrixMorphismPair (X j) (X i) (E j) (E i))
      (b : MatrixMorphismPair (X k) (X j) (E k) (E j)), a ∈ s i j → b ∈ s j k →
      (a.1 * b.1, b.2 ≫ a.2) ∈ Submodule.span ℂ (s i k)) :
    MorphismDiagrams X E x where
  hom i j := Submodule.span ℂ (s i j)
  identity := hid
  dagger := by
    intro i j a ha
    induction ha using Submodule.span_induction with
    | mem a ha => exact hdag a ha
    | zero =>
      simpa only [Prod.fst_zero, Prod.snd_zero, conjTranspose_zero,
        imageDagger_zero, Prod.mk_zero_zero] using (Submodule.span ℂ (s j i)).zero_mem
    | add a b _ _ ia ib =>
      simpa [conjTranspose_add] using (Submodule.span ℂ (s j i)).add_mem ia ib
    | smul c a _ ih =>
      simpa [conjTranspose_smul] using (Submodule.span ℂ (s j i)).smul_mem (star c) ih
  comp := by
    intro i j k a b ha hb
    induction ha using Submodule.span_induction with
    | mem a ha =>
      induction hb using Submodule.span_induction with
      | mem b hb => exact hcomp a b ha hb
      | zero =>
        simpa only [Prod.fst_zero, Prod.snd_zero, Matrix.mul_zero,
          Limits.zero_comp, Prod.mk_zero_zero] using (Submodule.span ℂ (s i k)).zero_mem
      | add b c _ _ ib ic =>
        simpa [Matrix.mul_add, Preadditive.add_comp] using
          (Submodule.span ℂ (s i k)).add_mem ib ic
      | smul c b _ ih =>
        simpa [mul_smul_comm, Linear.smul_comp] using
          (Submodule.span ℂ (s i k)).smul_mem c ih
    | zero =>
      simpa only [Prod.fst_zero, Prod.snd_zero, Matrix.zero_mul,
        Limits.comp_zero, Prod.mk_zero_zero] using (Submodule.span ℂ (s i k)).zero_mem
    | add a c _ _ ia ic =>
      simpa [Matrix.add_mul, Preadditive.comp_add] using
        (Submodule.span ℂ (s i k)).add_mem ia ic
    | smul c a _ ih =>
      simpa [smul_mul_assoc, Linear.comp_smul] using
        (Submodule.span ℂ (s i k)).smul_mem c ih
  gram i j := (hgram i j).span

@[simp] theorem ofSpan_hom
    (s : ∀ i j, Set (MatrixMorphismPair (X j) (X i) (E j) (E i)))
    (hgram : ∀ i j, GramMatch (x j) (s i j))
    (hid : ∀ i, ((1, 𝟙 (X i)) : MatrixMorphismPair (X i) (X i) (E i) (E i)) ∈
      Submodule.span ℂ (s i i))
    (hdag : ∀ {i j} (a : MatrixMorphismPair (X j) (X i) (E j) (E i)), a ∈ s i j →
      (a.1ᴴ, imageDagger partitionFunction traceFolds a.2) ∈ Submodule.span ℂ (s j i))
    (hcomp : ∀ {i j k} (a : MatrixMorphismPair (X j) (X i) (E j) (E i))
      (b : MatrixMorphismPair (X k) (X j) (E k) (E j)), a ∈ s i j → b ∈ s j k →
      (a.1 * b.1, b.2 ≫ a.2) ∈ Submodule.span ℂ (s i k)) (i j : ι) :
    (ofSpan s hgram hid hdag hcomp).hom i j = Submodule.span ℂ (s i j) := rfl

end Wormholes.TracePairingData.MorphismDiagrams
