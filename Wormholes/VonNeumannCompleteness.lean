module

public import Wormholes.VonNeumannNorm

/-!
# Completeness of the double-commutant hom spaces

The uniform-norm embedding into the dependent `ℓ∞` space has closed range:
its image is exactly the intersection of the commutation equations against
all bounded right families in the prime commutant. Evaluation and the right
families are continuous, so each equation is closed. Completeness then
pulls back along the isometric embedding.
-/

@[expose] public noncomputable section

open Set

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- Use the uniform structure induced by the uniform operator norm. -/
instance vNUniformSpace (A B : Obj) : UniformSpace (vNHom partitionFunction traceFolds A B) :=
  (vNNormedAddCommGroup partitionFunction traceFolds A B).toMetricSpace.toPseudoMetricSpace.toUniformSpace

/-- The hom-space topology is the topology of the uniform operator norm. -/
instance vNTopologicalSpace (A B : Obj) :
    TopologicalSpace (vNHom partitionFunction traceFolds A B) :=
  (vNUniformSpace partitionFunction traceFolds A B).toTopologicalSpace

/-- Bounded sets are taken for the uniform operator norm. -/
instance vNBornology (A B : Obj) : Bornology (vNHom partitionFunction traceFolds A B) :=
  (vNNormedAddCommGroup partitionFunction traceFolds A B).toMetricSpace.toPseudoMetricSpace.toBornology

/-- The uniform-norm embedding bundled as a linear isometry. -/
def vNToLpIsometry (A B : Obj) : vNHom partitionFunction traceFolds A B →ₗᵢ[ℂ]
    lp (fun X : Obj => bordisms.HSHom partitionFunction X A →L[ℂ] bordisms.HSHom partitionFunction X B)
      (⊤ : ENNReal) where
  toLinearMap := vNToLp partitionFunction traceFolds A B
  norm_map' _ := rfl

/-- Membership in `ℓ∞` supplies the bound automatically; the remaining
conditions for a double-commutant arrow are exactly commutation equations. -/
theorem range_vNToLp (A B : Obj) :
    Set.range (vNToLp partitionFunction traceFolds A B) =
      {f : lp (fun X : Obj => bordisms.HSHom partitionFunction X A →L[ℂ] bordisms.HSHom partitionFunction X B)
        (⊤ : ENNReal) |
        ∀ (X Y : Obj) (rightFamily : bordisms.RightFamily partitionFunction X Y),
          InCommutant partitionFunction traceFolds rightFamily →
          Commutes (fun W => f W) rightFamily} := by
  ext f
  constructor
  · rintro ⟨T, rfl⟩
    exact fun _ _ rightFamily hU => T.property.2 rightFamily hU
  · intro h
    let T : vNHom partitionFunction traceFolds A B :=
      ⟨fun X => f X,
        ⟨⟨‖f‖, fun X => lp.norm_apply_le_norm ENNReal.top_ne_zero f X⟩, h⟩⟩
    refine ⟨T, ?_⟩
    apply lp.ext
    rfl

/-- Every commutation equation is closed in the uniform norm, and hence
the image of the regular double commutant is closed in dependent `ℓ∞`. -/
theorem isClosed_range_vNToLp (A B : Obj) :
    IsClosed (Set.range (vNToLp partitionFunction traceFolds A B)) := by
  rw [range_vNToLp partitionFunction traceFolds A B]
  simp only [Commutes, Set.ofPred_forall]
  refine isClosed_iInter fun X => isClosed_iInter fun Y =>
    isClosed_iInter fun U => isClosed_iInter fun _hU => isClosed_iInter fun x => ?_
  apply isClosed_eq
  · exact (lp.evalCLM ℂ
      (fun W : Obj => bordisms.HSHom partitionFunction W A →L[ℂ] bordisms.HSHom partitionFunction W B)
      (⊤ : ENNReal) X).continuous.clm_apply continuous_const
  · exact (U B).continuous.comp
      ((lp.evalCLM ℂ
        (fun W : Obj => bordisms.HSHom partitionFunction W A →L[ℂ] bordisms.HSHom partitionFunction W B)
        (⊤ : ENNReal) Y).continuous.clm_apply continuous_const)

/-- The existing uniform-norm double-commutant hom space is complete. -/
instance vNCompleteSpace (A B : Obj) : CompleteSpace (vNHom partitionFunction traceFolds A B) := by
  apply (vNToLpIsometry partitionFunction traceFolds A B).isometry.isUniformInducing.completeSpace
  exact (isClosed_range_vNToLp partitionFunction traceFolds A B).isComplete

end Wormholes.TracePairingData
