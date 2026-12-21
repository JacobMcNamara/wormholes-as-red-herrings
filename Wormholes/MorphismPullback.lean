module

public import Wormholes.MorphismDiagrams

/-!
# Pulling matrix diagrams back to supported arrows

Frame coordinates are injective. Pulling back their image thus recovers
each original arrow space. In the other direction the round trip retains
exactly the matrix pairs whose second coordinate represents a supported arrow.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds} {ι : Type*}

theorem GramMatch.coordinates_injective {E : ι → Type*} (cylinders : bordisms.CylinderSemigroup)
    (X : ι → ProjectorImage bordisms partitionFunction traceFolds) (T : ∀ i, sectors.Resolution (X i))
      (i j : ι) :
    Function.Injective (GramMatch.coordinates (E := E) cylinders X T i j) := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext h₁ ((T j).decomposition.operator_injective cylinders (T i).decomposition h₂)

namespace MorphismDiagrams

variable (X : ι → ProjectorImage bordisms partitionFunction traceFolds) (E : ι → Type*) [∀ i, Fintype (E i)]
  (x : ∀ i, (X i).HSProjector) (cylinders : bordisms.CylinderSemigroup)
    (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ i, sectors.Resolution (X i)) (diagrams₁ : MatrixDiagrams E (fun i => (T i).decomposition.Ix cylinders))

/-- The inverse image of a matrix diagram space under the matrix coordinates. -/
def ofMatrix : MorphismDiagrams X E x where
  hom i j := (diagrams₁.hom i j).comap (GramMatch.coordinates cylinders X T i j)
  identity i := by
    change (1, (T i).decomposition.operator cylinders (T i).decomposition (𝟙 (X i))) ∈ diagrams₁.hom i i
    convert diagrams₁.identity i using 1
    apply Prod.ext
    · rfl
    · apply Matrix.ext
      intro a b
      have he := congrFun (congrFun ((T i).decomposition.operator_id cylinders) a) b
      by_cases hab : a = b
      · simpa only [Matrix.one_apply, ite_eq_left hab] using he
      · simpa only [Matrix.one_apply, ite_eq_right hab] using he
  dagger := by
    intro i j a ha
    change (a.1ᴴ, (T i).decomposition.operator cylinders (T j).decomposition (imageDagger partitionFunction
      traceFolds a.2)) ∈ diagrams₁.hom j i
    rw [(T j).decomposition.operator_dagger cylinders (T i).decomposition]
    exact diagrams₁.dagger (GramMatch.coordinates cylinders X T i j a) ha
  comp := by
    intro i j k a b ha hb
    change (a.1 * b.1, (T k).decomposition.operator cylinders (T i).decomposition (b.2 ≫
      a.2)) ∈ diagrams₁.hom i k
    rw [(T k).decomposition.operator_comp cylinders (T j).decomposition (T i).decomposition]
    exact diagrams₁.comp (GramMatch.coordinates cylinders X T i j a) (GramMatch.coordinates cylinders X T j
      k b) ha hb
  gram := by
    intro i j a ha b hb
    exact (diagrams₁.gram (GramMatch.coordinates cylinders X T i j a)
      (GramMatch.coordinates cylinders X T i j b) ha hb).trans
      ((T j).operator_pairing cylinders hi (x j) (x i) (T i).decomposition a.2 b.2)

theorem ofMatrix_mem_iff (i j : ι) (p : MatrixMorphismPair (X j) (X i) (E j) (E i)) :
    p ∈ (ofMatrix X E x cylinders hi T diagrams₁).hom i j ↔
      (p.1, (T j).decomposition.operator cylinders (T i).decomposition p.2) ∈ diagrams₁.hom i j := Iff.rfl

theorem matrix_ofMatrix_mem_iff (i j : ι) (a : MatrixPair E (fun k => (T k).decomposition.Ix cylinders) i j) :
    a ∈ ((ofMatrix X E x cylinders hi T diagrams₁).matrix cylinders hi T).hom i j ↔
      a ∈ diagrams₁.hom i j ∧ ∃ f : X j ⟶ X i, (T j).decomposition.operator cylinders (T i).decomposition f =
        a.2 := by
  rw [matrix_mem_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp, p.2, rfl⟩
  · rintro ⟨ha, f, hf⟩
    refine ⟨(a.1, f), ?_, Prod.ext rfl hf⟩
    rw [ofMatrix_mem_iff]
    change (a.1, (T j).decomposition.operator cylinders (T i).decomposition f) ∈ diagrams₁.hom i j
    rwa [hf, Prod.mk.eta]

/-- If the second matrices are all represented, no pairs are lost in the round trip. -/
theorem matrix_ofMatrix
    (h : ∀ i j, ∀ a ∈ diagrams₁.hom i j, ∃ f : X j ⟶ X i, (T j).decomposition.operator cylinders
      (T i).decomposition f = a.2)
    (i j : ι) : ((ofMatrix X E x cylinders hi T diagrams₁).matrix cylinders hi T).hom i j =
      diagrams₁.hom i j := by
  apply Submodule.ext
  intro a
  rw [matrix_ofMatrix_mem_iff]
  exact ⟨And.left, fun ha => ⟨ha, h i j a ha⟩⟩

/-- Passing to matrix coordinates and pulling back is exact on every arrow space. -/
theorem ofMatrix_matrix {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {E : ι → Type*}
    [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}
    (diagrams₂ : MorphismDiagrams X E x) (cylinders : bordisms.CylinderSemigroup)
      (hi : sectors.IntegralSectorDimensions cylinders)
    (T : ∀ i, sectors.Resolution (X i)) (i j : ι) :
    (ofMatrix X E x cylinders hi T (diagrams₂.matrix cylinders hi T)).hom i j = diagrams₂.hom i j :=
  Submodule.comap_map_eq_of_injective
    (GramMatch.coordinates_injective (E := E) cylinders X T i j) (diagrams₂.hom i j)

end MorphismDiagrams
end Wormholes.TracePairingData
