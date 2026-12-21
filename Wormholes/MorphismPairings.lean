module

public import Wormholes.MorphismEvaluation
public import Wormholes.DiagramPairings

/-!
# Maps on matrices and morphisms preserving the two inner products

Apply a map r to matrices and a map s to morphisms. Suppose they preserve
the two inner products and together map one set of pairs onto another.
Then the evaluation of s(f) is r applied to the evaluation of f.
This applies in particular to dualizing a tensor factor.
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
  (diagrams : MorphismDiagrams X E x) (i j k l : ι)
  (r : Matrix (E i) (E j) ℂ → Matrix (E k) (E l) ℂ)
  (s : (X j ⟶ X i) → (X l ⟶ X k))

/-- Surjectivity is required on the specified sets of pairs. The inner
product identities hold for arbitrary matrices and morphisms. -/
structure PairingPreservingSurjection : Prop where
  forward : ∀ p ∈ diagrams.hom i j, (r p.1, s p.2) ∈ diagrams.hom k l
  onto : ∀ q ∈ diagrams.hom k l, ∃ p ∈ diagrams.hom i j, (r p.1, s p.2) = q
  matrix : ∀ m n, ((r m)ᴴ * r n).trace = (mᴴ * n).trace
  arrow : ∀ f g, inner ℂ ((x l).outKet (s f)) ((x l).outKet (s g)) =
    inner ℂ ((x j).outKet f) ((x j).outKet g)

namespace PairingPreservingSurjection

variable {diagrams i j k l r s} (h : diagrams.PairingPreservingSurjection i j k l r s)
include h

theorem evaluates (f : X j ⟶ X i) (m : Matrix (E i) (E j) ℂ)
    (he : MatrixMorphismPair.Evaluates (x j) (diagrams.hom i j) f m) :
    MatrixMorphismPair.Evaluates (x l) (diagrams.hom k l) (s f) (r m) := by
  obtain ⟨g,hg⟩ := he.1
  refine ⟨⟨s g,h.forward _ hg⟩,?_⟩
  intro q hq
  obtain ⟨p,hp,rfl⟩ := h.onto q hq
  exact (h.matrix p.1 m).trans ((he.2 p hp).trans (h.arrow p.2 f).symm)

variable (cylinders : bordisms.CylinderSemigroup) {sectors : SectorRepresentatives bordisms partitionFunction
  traceFolds} (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ i, sectors.Resolution (X i))

theorem eval (f : X j ⟶ X i) :
    r (diagrams.eval cylinders hi T i j f) = diagrams.eval cylinders hi T k l (s f) :=
  (h.evaluates f _ (diagrams.evaluates cylinders hi T i j f)).unique (diagrams.evaluates cylinders hi T k l
    (s f))

theorem slide {O : ProjectorImage bordisms partitionFunction traceFolds} (resolution : sectors.Resolution O)
    (f : O ⟶ X i) (g : O ⟶ X j) (u : O ⟶ X k) (v : O ⟶ X l)
    (a : E i → ℂ) (b : E j → ℂ) (c : E k → ℂ) (d : E l → ℂ)
    (ha : s (imageDagger partitionFunction traceFolds g ≫ f) = imageDagger partitionFunction traceFolds v ≫ u)
    (hp : ∀ m : Matrix (E i) (E j) ℂ, star a ⬝ᵥ m.mulVec b = star c ⬝ᵥ (r m).mulVec d) :
    (diagrams.matrix cylinders hi T).Slide (K := resolution.decomposition.Ix cylinders)
      ⟨i, resolution.decomposition.operator cylinders (T i).decomposition f,a⟩ ⟨j,
        resolution.decomposition.operator cylinders (T j).decomposition g,b⟩
      ⟨k, resolution.decomposition.operator cylinders (T k).decomposition u,c⟩ ⟨l,
        resolution.decomposition.operator cylinders (T l).decomposition v,d⟩ := by
  refine (diagrams.matrix cylinders hi T).slide_of_preservesPairing _ _ _ _ r ?_ ?_ h.matrix hp ?_
  · intro p hp'
    obtain ⟨q,hq,rfl⟩ := (diagrams.matrix_mem_iff cylinders hi T i j p).mp hp'
    exact ⟨_,(diagrams.matrix_mem_iff cylinders hi T k l _).mpr ⟨_,h.forward _ hq,rfl⟩,rfl⟩
  · intro q hq
    obtain ⟨b,hb,rfl⟩ := (diagrams.matrix_mem_iff cylinders hi T k l q).mp hq
    obtain ⟨a,ha,rfl⟩ := h.onto b hb
    exact ⟨_,(diagrams.matrix_mem_iff cylinders hi T i j _).mpr ⟨_,ha,rfl⟩,rfl⟩
  · have he := h.eval cylinders hi T (imageDagger partitionFunction traceFolds g ≫ f)
    rw [ha] at he
    simp only [MorphismDiagrams.eval, LinearMap.comp_apply,
      (T j).decomposition.operator_comp cylinders resolution.decomposition (T i).decomposition,
      (T l).decomposition.operator_comp cylinders resolution.decomposition (T k).decomposition,
        resolution.decomposition.operator_dagger] at he
    exact he

end PairingPreservingSurjection
end Wormholes.TracePairingData.MorphismDiagrams
