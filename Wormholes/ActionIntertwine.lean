module

public import Wormholes.ActionComponent

/-!
# Comparing operations on two traced actions

A map carrying all generating pairs into the paired span commutes with
transfer if its source adjoint preserves the span of the group arrows.
The adjunction condition is needed only on the group generators.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


open Matrix

variable {X Y : ProjectorImage bordisms partitionFunction traceFolds}
  {B I C J : Type*} [Group B] [Group C] [Fintype I] [Fintype J]
  {M : MatrixAction B I} {N : MatrixAction C J}
  (a : X.TracedAction M) (b : Y.TracedAction N)
  (resolution₁ : sectors.Resolution X) (resolution₂ : sectors.Resolution Y)

theorem actionTransfer_pair_test_span (f g : X ⟶ X)
    (hg : (symmetricLaws.actionTransfer sectors a resolution₁ f, g) ∈ Submodule.span ℂ a.pairs)
    (m : Matrix I I ℂ) (d : X ⟶ X) (hd : (m,d) ∈ Submodule.span ℂ a.pairs) :
    inner ℂ (a.hsProjector.outKet d) (a.hsProjector.outKet f) =
      inner ℂ (a.hsProjector.outKet d) (a.hsProjector.outKet g) := by
  have hs (p : MatrixMorphismPair X X I I) (hp : p ∈ Submodule.span ℂ a.pairs) :
      inner ℂ (a.hsProjector.outKet p.2) (a.hsProjector.outKet f) =
        inner ℂ (a.hsProjector.outKet p.2) (a.hsProjector.outKet g) := by
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨k,rfl⟩ := hp
      exact symmetricLaws.actionTransfer_pair_test sectors a resolution₁ f g hg k
    | zero => simp
    | add p q _ _ hp hq => simp [inner_add_left, hp, hq]
    | smul c p _ hp => simp [inner_smul_left, hp]
  exact hs _ hd

theorem actionTransfer_intertwine
    (A : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) (L : (X ⟶ X) →ₗ[ℂ] (Y ⟶ Y))
    (hp : ∀ g, (A (M.mat g), L (a.act g)) ∈ Submodule.span ℂ b.pairs)
    (hq : ∀ k, ∃ p ∈ Submodule.span ℂ a.pairs, ∀ f : X ⟶ X,
      inner ℂ (b.hsProjector.outKet (b.act k)) (b.hsProjector.outKet (L f)) =
        inner ℂ (a.hsProjector.outKet p.2) (a.hsProjector.outKet f))
    (f : X ⟶ X) : symmetricLaws.actionTransfer sectors b resolution₂ (L f) = A (symmetricLaws.actionTransfer
      sectors a resolution₁ f) := by
  obtain ⟨g,hg⟩ := symmetricLaws.actionTransfer_pair_mem sectors a resolution₁ f
  refine symmetricLaws.actionTransfer_of_pair sectors b resolution₂ _ (L g) _ ?_ ?_
  · have hs (p : MatrixMorphismPair X X I I) (h : p ∈ Submodule.span ℂ a.pairs) :
        (A p.1,L p.2) ∈ Submodule.span ℂ b.pairs := by
      induction h using Submodule.span_induction with
      | mem p h =>
        obtain ⟨k,rfl⟩ := h
        exact hp k
      | zero =>
        simp only [Prod.fst_zero, Prod.snd_zero, map_zero]
        exact Submodule.zero_mem _
      | add p q _ _ ih jh =>
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        exact Submodule.add_mem _ ih jh
      | smul c p _ ih =>
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul]
        exact Submodule.smul_mem _ c ih
    exact hs _ hg
  · intro k
    obtain ⟨p,hd,he⟩ := hq k
    rw [he, he, symmetricLaws.actionTransfer_pair_test_span sectors a resolution₁ f g hg p.1 p.2 hd]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
