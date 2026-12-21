module

public import Wormholes.InsertionPhase

/-!
# Parity signs preserve complete orthogonal families
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker Classical

namespace MorphismDiagrams
variable {boundaryOps : BoundaryOps kets} {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ i, Fintype (E i)] [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  {symmetricLaws : boundaryOps.SymmetricLaws} {sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds}
  {K : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}
  {ι₀ : Type*} [Fintype ι₀] (A : ι₀ → TensorInsertion symmetricLaws sectors K diagrams) (k : K.HSProjector)

namespace OrthonormalInsertions

variable (s : κ → ℂ) (hs : diagrams.Preserves s)
  (he : ∀ a, s a ^ 2 = 1) (ha : ∀ c a, s ((A c).withFactor a) = s a)

private theorem cancel_phase (a : κ) (hz : s a ^ 2 = 1) :
    star (s a) = s a ∧ s a * s a = 1 := by
  refine ⟨?_, by rw [← pow_two, hz]⟩
  rcases sq_eq_one_iff.mp hz with h | h <;> simp [h]

include he in
theorem phase (h : OrthonormalInsertions A k) :
    OrthonormalInsertions (fun c => (A c).phase s hs (ha c)) k := by
  constructor
  · intro T J j c d p q
    rw [(A c).phase_forward s hs (ha c), (A d).phase_forward s hs (ha d),
      diagrams.kernelOfHom_scale_left, diagrams.kernelOfHom_scale_right, h.columns]
    split
    · by_cases hz : s p.label = s q.label
      · rw [hz, (cancel_phase s _ (he q.label)).1, ← mul_assoc,
          (cancel_phase s _ (he q.label)).2, one_mul]
      · rw [Preserves.kernel (symmetricLaws := symmetricLaws) hs T p q hz, mul_zero, mul_zero]
    · rw [mul_zero, mul_zero]
  · intro T J j p q
    simp only [TensorInsertion.phase_backward, diagrams.kernelOfHom_scale_left, diagrams.kernelOfHom_scale_right,
      star_star, ← Finset.mul_sum]
    rw [h.rows]
    by_cases hz : s p.label = s q.label
    · rw [hz, (cancel_phase s _ (he q.label)).1, ← mul_assoc,
        (cancel_phase s _ (he q.label)).2, one_mul]
    · rw [Preserves.kernel (symmetricLaws := symmetricLaws) hs T p q hz, mul_zero, mul_zero]

end OrthonormalInsertions


end MorphismDiagrams
end Wormholes.TracePairingData
