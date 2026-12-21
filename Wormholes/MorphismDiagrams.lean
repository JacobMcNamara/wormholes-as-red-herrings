module
public import Wormholes.MatchedDiagrams

/-!
# Matrices and morphisms with the same Hilbert–Schmidt inner products

For each i take an object Xᵢ of the baby universe category, given
as the image of a projector, and a finite index set Eᵢ. The pairs
(M,f) in `hom i j` consist of a matrix M : ℂ^{Eⱼ} → ℂ^{Eᵢ} and a
morphism f : Xⱼ → Xᵢ. The order of the indices is row, column.

These spaces contain the identities, are closed under adjoints and
composition, and preserve the inner products of `GramMatch`.
Choosing decompositions of Xᵢ into simple objects writes f as a
matrix as well, using the dimensions of (9.9).
-/
@[expose] public noncomputable section
open CategoryTheory Matrix
open scoped Classical
namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

/-- The subspaces of pairs (M,f) used in the proof of (9.11). -/
structure MorphismDiagrams {ι : Type*} (X : ι → ProjectorImage bordisms partitionFunction traceFolds)
    (E : ι → Type*)
    [∀ i, Fintype (E i)] (x : ∀ i, (X i).HSProjector) where
  hom : ∀ i j, Submodule ℂ (MatrixMorphismPair (X j) (X i) (E j) (E i))
  identity : ∀ i, ((1, 𝟙 (X i)) : MatrixMorphismPair (X i) (X i) (E i) (E i)) ∈ hom i i
  dagger : ∀ {i j} (a : MatrixMorphismPair (X j) (X i) (E j) (E i)),
    a ∈ hom i j → (a.1ᴴ, imageDagger partitionFunction traceFolds a.2) ∈ hom j i
  comp : ∀ {i j k} (a : MatrixMorphismPair (X j) (X i) (E j) (E i))
      (b : MatrixMorphismPair (X k) (X j) (E k) (E j)),
    a ∈ hom i j → b ∈ hom j k → (a.1*b.1, b.2 ≫ a.2) ∈ hom i k
  gram : ∀ i j, GramMatch (x j) (hom i j : Set (MatrixMorphismPair (X j) (X i) (E j) (E i)))

namespace MorphismDiagrams
variable {ι : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {E : ι → Type*}
  [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}
  (diagrams : MorphismDiagrams X E x) (cylinders : bordisms.CylinderSemigroup)
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ i, sectors.Resolution (X i))

/-- Express the morphisms in bases from the sector decompositions. -/
def matrix : MatrixDiagrams E (fun i => (T i).decomposition.Ix cylinders) where
  hom i j := (diagrams.hom i j).map (GramMatch.coordinates cylinders X T i j)
  identity i := by
    refine ⟨(1, 𝟙 (X i)), diagrams.identity i, ?_⟩
    apply Prod.ext
    · rfl
    · apply Matrix.ext
      intro a b
      have he := congrFun (congrFun ((T i).decomposition.operator_id cylinders) a) b
      by_cases hab : a = b
      · simpa only [GramMatch.coordinates_apply, Matrix.one_apply, ite_eq_left hab] using he
      · simpa only [GramMatch.coordinates_apply, Matrix.one_apply, ite_eq_right hab] using he
  dagger := by
    intro i j a ha
    obtain ⟨p,hp,rfl⟩ := ha
    refine ⟨(p.1ᴴ, imageDagger partitionFunction traceFolds p.2), diagrams.dagger p hp, ?_⟩
    exact Prod.ext rfl ((T j).decomposition.operator_dagger cylinders (T i).decomposition p.2)
  comp := by
    intro i j k a b ha hb
    obtain ⟨p,hp,rfl⟩ := ha
    obtain ⟨q,hq,rfl⟩ := hb
    refine ⟨(p.1*q.1, q.2 ≫ p.2), diagrams.comp p q hp hq, ?_⟩
    exact Prod.ext rfl ((T k).decomposition.operator_comp cylinders (T j).decomposition (T i).decomposition
      q.2 p.2)
  trace_eq := by
    intro i a ha
    obtain ⟨p,hp,rfl⟩ := ha
    have he := (diagrams.gram i i).operator cylinders hi (x i) (T i) (T i).decomposition
      (1, 𝟙 (X i)) p (diagrams.identity i) hp
    simpa only [conjTranspose_one, Matrix.one_mul, (T i).decomposition.operator_id cylinders,
      GramMatch.coordinates_apply] using he

/-- Membership is exactly the image of a pair in the original arrow-diagram space. -/
theorem matrix_mem_iff (i j : ι) (a : MatrixPair E (fun k => (T k).decomposition.Ix cylinders) i j) :
    a ∈ (diagrams.matrix cylinders hi T).hom i j ↔
      ∃ p ∈ diagrams.hom i j, (p.1, (T j).decomposition.operator cylinders (T i).decomposition p.2) = a := by
  rfl

end MorphismDiagrams
end Wormholes.TracePairingData
