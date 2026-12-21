module

public import Wormholes.BUDirectSum
public import Wormholes.BUNorm

/-!
# Uniformly bounded direct sums of arrows

An operator on each summand, with a common norm bound, acts on the
orthogonal direct sum. This constructs the projection onto the sum of
any family of projection images without a finiteness assumption.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BUSum

set_option synthInstance.maxHeartbeats 35000
set_option maxHeartbeats 700000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {ι : Type w} {X Y : ι → BUSum.{w} bordisms partitionFunction traceFolds}
  (f : ∀ i, X i ⟶ Y i) {M : ℝ} (hm : 0 ≤ M) (hb : ∀ i, ‖f i‖ ≤ M)

theorem block_bound (A : Obj) (i : ι) (b : ‖f i‖ ≤ M) :
    ‖(f i).val A‖ ≤ M := (norm_at_le (f i) A).trans b

/-- A uniformly bounded family of morphisms Xᵢ → Yᵢ acts
diagonally from ⨁ᵢ ⟨⟨A | Xᵢ⟩⟩ to ⨁ᵢ ⟨⟨A | Yᵢ⟩⟩ for every A. -/
def diagonal : sum X ⟶ sum Y :=
  mkHom (M := M) (fun A => (flatten Y A).toLinearIsometry.toContinuousLinearMap.comp
    ((lpMap (fun i => (f i).val A) ⟨M, fun i => block_bound f A i (hb i)⟩).comp
      (flatten X A).symm.toLinearIsometry.toContinuousLinearMap))
    (fun A => by
      apply ContinuousLinearMap.opNorm_le_bound _ hm
      intro x
      let L := lpMap (fun i => (f i).val A) ⟨M, fun i => block_bound f A i (hb i)⟩
      have hL : ‖L‖ ≤ M :=
        lpMap_norm_le _ ⟨M, fun i => block_bound f A i (hb i)⟩ hm (fun i => block_bound f A i (hb i))
      change ‖flatten Y A (L ((flatten X A).symm x))‖ ≤ M * ‖x‖
      rw [LinearIsometryEquiv.norm_map]
      refine (L.le_opNorm _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)) (by
        intro A B U h x
        apply lp.ext
        funext a
        rcases a with ⟨i,j⟩
        exact congrArg (fun z : (Y i).overlapSpace A => z j)
          ((f i).property A B U h ((flatten X B).symm x i)))

theorem diagonal_apply (A : Obj) (x : (sum X).overlapSpace A) :
    (diagonal f hm hb).val A x = flatten Y A
      (lpMap (fun i => (f i).val A) ⟨M, fun i => block_bound f A i (hb i)⟩
        ((flatten X A).symm x)) := rfl

theorem ιSum_diagonal (i : ι) : ιSum X i ≫ diagonal f hm hb = f i ≫ ιSum Y i := by
  apply arrow_ext
  intro A x
  rw [comp_apply, comp_apply, diagonal_apply, ιSum_apply, ιSum_apply,
    LinearIsometryEquiv.symm_apply_apply, lpMap_single]

theorem diagonal_dagger_ιSum (i : ι) :
    diagonal f hm hb ≫ dagger (ιSum Y i) = dagger (ιSum X i) ≫ f i := by
  apply arrow_ext
  intro A x
  rw [comp_apply, comp_apply, diagonal_apply, dagger_ιSum_apply, dagger_ιSum_apply,
    LinearIsometryEquiv.symm_apply_apply, lpMap_apply]

theorem dagger_diagonal :
    dagger (diagonal f hm hb) = diagonal (fun i => dagger (f i)) hm
      (fun i => (dagger_norm (f i)).le.trans (hb i)) := by
  apply sum_hom_ext Y
  intro i
  rw [ιSum_diagonal]
  simpa only [dagger_comp, dagger_dagger] using
    congrArg dagger (diagonal_dagger_ιSum f hm hb i)

end Wormholes.TracePairingData.BUSum
