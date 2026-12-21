module

public import Wormholes.MorphismEvaluation
public import Wormholes.TransferActions

/-!
# Range and postcomposition of arrow evaluation

The matrices occurring in a diagram space are exactly the evaluation range.
Postcomposition by a diagram arrow acts on evaluation by its paired matrix.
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
  (diagrams : MorphismDiagrams X E x) (cylinders : bordisms.CylinderSemigroup)
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ i, sectors.Resolution (X i))

/-- The first-coordinate image of a diagram space is the range of evaluation. -/
theorem eval_mem_iff (i j : ι) (m : Matrix (E i) (E j) ℂ) :
    (∃ g, (m,g) ∈ diagrams.hom i j) ↔ ∃ f, diagrams.eval cylinders hi T i j f = m := by
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g, ?_⟩
    exact (diagrams.matrix cylinders hi T).transfer_pair i j
      (m,(T j).decomposition.operator cylinders (T i).decomposition g)
      ((diagrams.matrix_mem_iff cylinders hi T i j _).mpr ⟨(m,g),hg,rfl⟩)
  · rintro ⟨f,rfl⟩
    exact (diagrams.evaluates cylinders hi T i j f).1

/-- Postcomposition by a represented diagram arrow multiplies evaluation on
the left by its matrix coordinate. -/
theorem eval_post {i j k : ι} (p : MatrixMorphismPair (X i) (X k) (E i) (E k))
    (hp : p ∈ diagrams.hom k i) (f : X j ⟶ X i) :
    diagrams.eval cylinders hi T k j (f ≫ p.2) = p.1 * diagrams.eval cylinders hi T i j f := by
  simp only [eval, LinearMap.comp_apply,
    (T j).decomposition.operator_comp cylinders (T i).decomposition (T k).decomposition]
  exact (diagrams.matrix cylinders hi T).transfer_mul_left
    (p.1,(T i).decomposition.operator cylinders (T k).decomposition p.2)
    ((diagrams.matrix_mem_iff cylinders hi T k i _).mpr ⟨p,hp,rfl⟩)
    ((T j).decomposition.operator cylinders (T i).decomposition f)

end Wormholes.TracePairingData.MorphismDiagrams
