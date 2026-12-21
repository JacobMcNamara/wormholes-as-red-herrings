module

public import Wormholes.MorphismRange
public import Wormholes.MorphismPairings

/-!
# Slides from compatibility with evaluation

A pairing-preserving matrix map and an equivalence of supported arrows
induce a slide whenever they intertwine evaluation. It suffices to control
the evaluation ranges, rather than the individual paired diagrams.
-/

@[expose] public noncomputable section
open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData.MorphismDiagrams

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {ι : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}
  (diagrams : MorphismDiagrams X E x) (cylinders : bordisms.CylinderSemigroup)
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ i, sectors.Resolution (X i))

/-- Evaluation compatibility and preservation of matrix pairings imply the
slide identity for amplitude products related by an arrow equivalence. -/
theorem slide_of_eval (i j k l : ι)
    (r : Matrix (E i) (E j) ℂ → Matrix (E k) (E l) ℂ)
    (s : (X j ⟶ X i) ≃ (X l ⟶ X k))
    (he : ∀ f, r (diagrams.eval cylinders hi T i j f) = diagrams.eval cylinders hi T k l (s f))
    (hm : ∀ m n, ((r m)ᴴ * r n).trace = (mᴴ * n).trace)
    {O : ProjectorImage bordisms partitionFunction traceFolds} (resolution : sectors.Resolution O)
    (f : O ⟶ X i) (g : O ⟶ X j) (u : O ⟶ X k) (v : O ⟶ X l)
    (a : E i → ℂ) (b : E j → ℂ) (c : E k → ℂ) (d : E l → ℂ)
    (ha : s (imageDagger partitionFunction traceFolds g ≫ f) = imageDagger partitionFunction traceFolds v ≫ u)
    (hp : ∀ m : Matrix (E i) (E j) ℂ,
      star a ⬝ᵥ m.mulVec b = star c ⬝ᵥ (r m).mulVec d) :
    (diagrams.matrix cylinders hi T).Slide (K := resolution.decomposition.Ix cylinders)
      ⟨i, resolution.decomposition.operator cylinders (T i).decomposition f,a⟩
      ⟨j, resolution.decomposition.operator cylinders (T j).decomposition g,b⟩
      ⟨k, resolution.decomposition.operator cylinders (T k).decomposition u,c⟩
      ⟨l, resolution.decomposition.operator cylinders (T l).decomposition v,d⟩ := by
  refine (diagrams.matrix cylinders hi T).slide_of_preservesPairing _ _ _ _ r ?_ ?_ hm hp ?_
  · intro p hp'
    obtain ⟨q,hq,rfl⟩ := (diagrams.matrix_mem_iff cylinders hi T i j p).mp hp'
    obtain ⟨f',hf'⟩ := (diagrams.eval_mem_iff cylinders hi T i j q.1).mp ⟨q.2,hq⟩
    obtain ⟨b',hb'⟩ := (diagrams.eval_mem_iff cylinders hi T k l (r q.1)).mpr
      ⟨s f', (he f').symm.trans (congrArg r hf')⟩
    exact ⟨_,(diagrams.matrix_mem_iff cylinders hi T k l _).mpr ⟨(r q.1,b'),hb',rfl⟩,rfl⟩
  · intro q hq
    obtain ⟨b',hb',rfl⟩ := (diagrams.matrix_mem_iff cylinders hi T k l q).mp hq
    obtain ⟨g',hg'⟩ := (diagrams.eval_mem_iff cylinders hi T k l b'.1).mp ⟨b'.2,hb'⟩
    obtain ⟨f',rfl⟩ := s.surjective g'
    obtain ⟨a',ha'⟩ := (diagrams.evaluates cylinders hi T i j f').1
    refine ⟨_,(diagrams.matrix_mem_iff cylinders hi T i j _).mpr
      ⟨(diagrams.eval cylinders hi T i j f',a'),ha',rfl⟩,?_⟩
    exact hg'.symm.trans (he f').symm
  · have ht := he (imageDagger partitionFunction traceFolds g ≫ f)
    rw [ha] at ht
    simp only [eval, LinearMap.comp_apply,
      (T j).decomposition.operator_comp cylinders resolution.decomposition (T i).decomposition,
      (T l).decomposition.operator_comp cylinders resolution.decomposition (T k).decomposition,
        resolution.decomposition.operator_dagger] at ht
    exact ht

end Wormholes.TracePairingData.MorphismDiagrams
