module

public import Wormholes.GramMatch
public import Wormholes.DiagramSpan

/-!
# Matrix diagrams from Gram-matched supported arrows

Paired arrow generators give paired matrix generators in the chosen direct sum decompositions.
Gram matching against the identity gives the ordinary trace law, while
taking matrices preserves the dagger and composition on the generated spans.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData.GramMatch

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds} {ι : Type*} {E : ι → Type*}
  (cylinders : bordisms.CylinderSemigroup) (X : ι → ProjectorImage bordisms partitionFunction traceFolds)
  (T : ∀ i, sectors.Resolution (X i))

/-- Replace the supported-arrow coordinate of a pair by its matrix. -/
def coordinates (i j : ι) :
    MatrixMorphismPair (X j) (X i) (E j) (E i) →ₗ[ℂ]
      MatrixPair E (fun k => (T k).decomposition.Ix cylinders) i j where
  toFun a := (a.1, (T j).decomposition.operator cylinders (T i).decomposition a.2)
  map_add' a b := by simp
  map_smul' c a := by simp

@[simp]
theorem coordinates_apply (i j : ι) (a : MatrixMorphismPair (X j) (X i) (E j) (E i)) :
    coordinates cylinders X T i j a = (a.1, (T j).decomposition.operator cylinders (T i).decomposition a.2) :=
      rfl

variable [∀ i, Fintype (E i)]
  (hi : sectors.IntegralSectorDimensions cylinders) (x : ∀ i, (X i).HSProjector)
  (s : ∀ i j, Set (MatrixMorphismPair (X j) (X i) (E j) (E i)))
  (hid : ∀ i, ((1, 𝟙 (X i)) : MatrixMorphismPair (X i) (X i) (E i) (E i)) ∈
    Submodule.span ℂ (s i i))
  (hdag : ∀ {i j} (a : MatrixMorphismPair (X j) (X i) (E j) (E i)), a ∈ s i j →
    (a.1ᴴ, imageDagger partitionFunction traceFolds a.2) ∈ Submodule.span ℂ (s j i))
  (hcomp : ∀ {i j k} (a : MatrixMorphismPair (X j) (X i) (E j) (E i))
      (b : MatrixMorphismPair (X k) (X j) (E k) (E j)), a ∈ s i j → b ∈ s j k →
    (a.1 * b.1, b.2 ≫ a.2) ∈ Submodule.span ℂ (s i k))
  (hgram : ∀ i j, GramMatch (x j) (s i j))

/-- Gram-matched paired arrow generators determine a system of matrix diagrams. -/
def matrixDiagrams : MatrixDiagrams E (fun i => (T i).decomposition.Ix cylinders) :=
  MatrixDiagrams.ofGenerators (fun i j => coordinates cylinders X T i j '' s i j)
    (by
      intro i
      have hm := Submodule.apply_mem_span_image_of_mem_span (coordinates cylinders X T i i) (hid i)
      change (1, (T i).decomposition.operator cylinders (T i).decomposition (𝟙 (X i))) ∈ _ at hm
      convert hm using 1
      apply Prod.ext
      · rfl
      · symm
        apply Matrix.ext
        intro a b
        have he := congrFun (congrFun ((T i).decomposition.operator_id cylinders) a) b
        by_cases hab : a = b
        · simpa only [Matrix.one_apply, ite_eq_left hab] using he
        · simpa only [Matrix.one_apply, ite_eq_right hab] using he)
    (by
      intro i j a ha
      obtain ⟨p, hp, rfl⟩ := ha
      have hm := Submodule.apply_mem_span_image_of_mem_span (coordinates cylinders X T j i) (hdag p hp)
      change (p.1ᴴ, (T i).decomposition.operator cylinders (T j).decomposition (imageDagger partitionFunction
        traceFolds p.2)) ∈ _ at hm
      simpa only [(T j).decomposition.operator_dagger cylinders (T i).decomposition, coordinates_apply] using hm)
    (by
      intro i j k a b ha hb
      obtain ⟨p, hp, rfl⟩ := ha
      obtain ⟨q, hq, rfl⟩ := hb
      have hm := Submodule.apply_mem_span_image_of_mem_span (coordinates cylinders X T i k)
        (hcomp p q hp hq)
      change (p.1 * q.1, (T k).decomposition.operator cylinders (T i).decomposition (q.2 ≫ p.2)) ∈ _ at hm
      simpa only [(T k).decomposition.operator_comp cylinders (T j).decomposition (T i).decomposition,
        coordinates_apply] using hm)
    (by
      intro i a ha
      obtain ⟨p, hp, rfl⟩ := ha
      have he := (hgram i i).span.operator cylinders hi (x i) (T i) (T i).decomposition
        (1, 𝟙 (X i)) p (hid i) (Submodule.subset_span hp)
      simpa only [conjTranspose_one, Matrix.one_mul, (T i).decomposition.operator_id cylinders,
        coordinates_apply] using he)

/-- Every original matched pair belongs to the resulting matrix diagram space. -/
theorem matrixDiagrams_mem {i j : ι} (a : MatrixMorphismPair (X j) (X i) (E j) (E i))
    (ha : a ∈ s i j) :
    (a.1, (T j).decomposition.operator cylinders (T i).decomposition a.2) ∈
      (matrixDiagrams cylinders X T hi x s hid hdag hcomp hgram).hom i j :=
  Submodule.subset_span ⟨a, ha, rfl⟩

end Wormholes.TracePairingData.GramMatch
