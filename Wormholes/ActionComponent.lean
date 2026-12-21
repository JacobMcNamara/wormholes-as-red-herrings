module

public import Wormholes.TensorTransfer
public import Wormholes.GramMatch

/-!
# Lifting the transferred matrix to a supported arrow

The transfer is represented by a pair in the linear span of the two
actions. Its difference from the original arrow is orthogonal to every
group arrow. These conditions together characterize the transfer.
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

variable {X : ProjectorImage bordisms partitionFunction traceFolds}
  {B I : Type*} [Group B] [Fintype I] {M : MatrixAction B I}
  (a : X.TracedAction M) (resolution : sectors.Resolution X)

theorem actionTransfer_pair_mem (f : X ⟶ X) :
    ∃ g : X ⟶ X, (symmetricLaws.actionTransfer sectors a resolution f, g) ∈ Submodule.span ℂ a.pairs := by
  have hm := symmetricLaws.actionTransfer_mem sectors a resolution f
  generalize symmetricLaws.actionTransfer sectors a resolution f = m at hm ⊢
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨k,rfl⟩ := hm
    exact ⟨a.act k,Submodule.subset_span (s := a.pairs) ⟨k,rfl⟩⟩
  | zero => exact ⟨0, (Submodule.span ℂ a.pairs).zero_mem⟩
  | add u v _ _ hu hv =>
    obtain ⟨g,hg⟩ := hu
    obtain ⟨h,hh⟩ := hv
    exact ⟨g + h, (Submodule.span ℂ a.pairs).add_mem hg hh⟩
  | smul c v _ hv =>
    obtain ⟨h,hh⟩ := hv
    exact ⟨c • h, (Submodule.span ℂ a.pairs).smul_mem c hh⟩

theorem actionTransfer_pair_ortho (f g : X ⟶ X)
    (hg : (symmetricLaws.actionTransfer sectors a resolution f, g) ∈ Submodule.span ℂ a.pairs) (k : B) :
    inner ℂ (a.hsProjector.outKet (a.act k)) (a.hsProjector.outKet (f-g)) = 0 := by
  have he := (a.gramMatch cylinders).span _ (Submodule.subset_span (s := a.pairs) ⟨k,rfl⟩) _ hg
  change ((M.mat k)ᴴ * symmetricLaws.actionTransfer sectors a resolution f).trace =
    inner ℂ (a.hsProjector.outKet (a.act k)) (a.hsProjector.outKet g) at he
  rw [M.dagger, Matrix.trace_mul_comm, symmetricLaws.actionTransfer_pairing sectors a resolution, inv_inv] at he
  change inner ℂ _ (a.hsProjector.outKetLinear X (f-g)) = _
  rw [map_sub, inner_sub_right]
  exact sub_eq_zero.mpr he

theorem actionTransfer_of_pair (f g : X ⟶ X) (m : Matrix I I ℂ)
    (hm : (m,g) ∈ Submodule.span ℂ a.pairs)
    (he : ∀ k, inner ℂ (a.hsProjector.outKet (a.act k)) (a.hsProjector.outKet f) =
      inner ℂ (a.hsProjector.outKet (a.act k)) (a.hsProjector.outKet g)) :
    symmetricLaws.actionTransfer sectors a resolution f = m := by
  have hm' : ∀ p ∈ Submodule.span ℂ a.pairs, p.1 ∈ Submodule.span ℂ (Set.range M.mat) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨k,rfl⟩ := hp
      exact Submodule.subset_span ⟨k,rfl⟩
    | zero => exact Submodule.zero_mem _
    | add p q _ _ hp hq => exact Submodule.add_mem _ hp hq
    | smul c p _ hp => exact Submodule.smul_mem _ c hp
  refine symmetricLaws.actionTransfer_unique sectors a resolution f m (hm' _ hm) ?_
  intro k
  have hp := (a.gramMatch cylinders).span _ (Submodule.subset_span (s := a.pairs) ⟨k⁻¹,rfl⟩) _ hm
  change ((M.mat k⁻¹)ᴴ * m).trace =
    inner ℂ (a.hsProjector.outKet (a.act k⁻¹)) (a.hsProjector.outKet g) at hp
  rw [M.dagger, inv_inv, Matrix.trace_mul_comm, ← he] at hp
  exact hp

theorem actionTransfer_of_tests (f g : X ⟶ X)
    (he : ∀ k, inner ℂ (a.hsProjector.outKet (a.act k)) (a.hsProjector.outKet f) =
      inner ℂ (a.hsProjector.outKet (a.act k)) (a.hsProjector.outKet g)) :
    symmetricLaws.actionTransfer sectors a resolution f = symmetricLaws.actionTransfer sectors a resolution
      g := by
  apply symmetricLaws.actionTransfer_unique sectors a resolution f _ (symmetricLaws.actionTransfer_mem sectors
    a resolution g)
  intro k
  rw [symmetricLaws.actionTransfer_pairing, he]

theorem actionTransfer_pair_test (f g : X ⟶ X)
    (hg : (symmetricLaws.actionTransfer sectors a resolution f, g) ∈ Submodule.span ℂ a.pairs) (k : B) :
    inner ℂ (a.hsProjector.outKet (a.act k)) (a.hsProjector.outKet f) =
      inner ℂ (a.hsProjector.outKet (a.act k)) (a.hsProjector.outKet g) := by
  have he := symmetricLaws.actionTransfer_pair_ortho sectors a resolution f g hg k
  change inner ℂ _ (a.hsProjector.outKetLinear X (f-g)) = 0 at he
  rw [map_sub, inner_sub_right, sub_eq_zero] at he
  exact he

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
