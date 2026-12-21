module

public import Wormholes.SingleDiagrams
public import Wormholes.TwoActionsSpan
public import Wormholes.TensorBasisPairing

/-!
# Frobenius reciprocity for the comparison on tensor powers

Evaluate f ∈ End(X^(n+1)) on matrices and use the first output
as a dual input. This agrees with the evaluation of the corresponding
morphism X^(n+1) ⊔ X̄ → X^n. The comparison holds for arbitrary f,
including morphisms outside the span of permutations.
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


variable (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index) (n : ℕ)

open Matrix
open ProjectorImage.TracedAction

variable (resolution₁ : sectors.Resolution (symmetricLaws.powerObj sectors i n)) (resolution₂ :
  sectors.Resolution (symmetricLaws.singleDual sectors i n))

theorem powerEval_pairing (f : symmetricLaws.powerObj sectors i n ⟶ symmetricLaws.powerObj sectors i n)
    (k : Equiv.Perm (Fin n)) :
    (((symmetricLaws.wordAction sectors twistLaws i n).mat k)ᴴ * symmetricLaws.powerEval sectors twistLaws
      i n f).trace =
      inner ℂ ((symmetricLaws.powerHSProjector sectors i n).outKet (symmetricLaws.powerAction sectors i n k).hom)
        ((symmetricLaws.powerHSProjector sectors i n).outKet f) := by
  rw [MatrixAction.dagger, Matrix.trace_mul_comm]
  have he := symmetricLaws.actionTransfer_pairing sectors (symmetricLaws.tracedPower sectors twistLaws i n)
    (symmetricLaws.powerResolution sectors i n) f k⁻¹
  rw [inv_inv] at he
  exact he

theorem powerEval_dualizeFirstIndex_mem (f : symmetricLaws.powerObj sectors i (n+1) ⟶
    symmetricLaws.powerObj sectors i (n+1)) :
    dualizeFirstIndex (sectors.d cylinders i) n (symmetricLaws.powerEval sectors twistLaws i (n+1) f) ∈
      Submodule.span ℂ (Set.range (symmetricLaws.dualizePermutation sectors twistLaws i n)) := by
  have hm : symmetricLaws.powerEval sectors twistLaws i (n+1) f ∈
      Submodule.span ℂ (Set.range (symmetricLaws.wordAction sectors twistLaws i (n+1)).mat) :=
    symmetricLaws.actionTransfer_mem sectors (symmetricLaws.tracedPower sectors twistLaws i (n+1))
      (symmetricLaws.powerResolution sectors i (n+1)) f
  generalize symmetricLaws.powerEval sectors twistLaws i (n+1) f = m at hm ⊢
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨k,rfl⟩ := hm
    exact Submodule.subset_span ⟨k,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add m n _ _ hm hn => rw [map_add]; exact Submodule.add_mem _ hm hn
  | smul c m _ hm => rw [map_smul]; exact Submodule.smul_mem _ c hm

theorem dualizePermutation_test (f : symmetricLaws.powerObj sectors i (n+1) ⟶ symmetricLaws.powerObj sectors i
    (n+1))
    (k : Equiv.Perm (Fin (n+1))) :
    ((symmetricLaws.dualizePermutation sectors twistLaws i n k)ᴴ * dualizeFirstIndex (sectors.d cylinders i) n
      (symmetricLaws.powerEval sectors twistLaws i (n+1) f)).trace =
      ((resolution₂.decomposition.operator cylinders resolution₁.decomposition
        (symmetricLaws.dualizePowerPermutation sectors i n k))ᴴ *
        resolution₂.decomposition.operator cylinders resolution₁.decomposition
          (symmetricLaws.dualizePowerOutput sectors i n f)).trace := by
  unfold dualizePermutation dualizePowerPermutation
  rw [dualizeFirstIndex_pairing, symmetricLaws.powerEval_pairing,
    resolution₂.operator_pairing cylinders (symmetricLaws.integralSectorDimensions sectors)
      (symmetricLaws.singleAction sectors twistLaws i n).hsProjector
      (symmetricLaws.powerHSProjector sectors i n), symmetricLaws.dualizePowerOutput_pairing]

theorem single_transfer_dualizeFirstOutput (f : symmetricLaws.powerObj sectors i (n+1) ⟶
    symmetricLaws.powerObj sectors i (n+1)) :
    (symmetricLaws.singleDiagrams sectors twistLaws i n resolution₁ resolution₂).transfer false true
      (resolution₂.decomposition.operator cylinders resolution₁.decomposition (symmetricLaws.dualizePowerOutput
        sectors i n f)) =
      dualizeFirstIndex (sectors.d cylinders i) n (symmetricLaws.powerEval sectors twistLaws i (n+1) f) :=
  (symmetricLaws.singleSystem sectors twistLaws i n resolution₁ resolution₂).transfer_unique
    (resolution₂.decomposition.operator cylinders resolution₁.decomposition (symmetricLaws.dualizePowerOutput
      sectors i n f))
    (dualizeFirstIndex (sectors.d cylinders i) n (symmetricLaws.powerEval sectors twistLaws i (n+1) f))
    (symmetricLaws.powerEval_dualizeFirstIndex_mem sectors twistLaws i n f)
      (symmetricLaws.dualizePermutation_test sectors twistLaws i n resolution₁ resolution₂ f)

theorem single_transfer_vector (f : symmetricLaws.powerObj sectors i (n+1) ⟶ symmetricLaws.powerObj sectors i
    (n+1))
    (a : (Fin n → Fin (sectors.d cylinders i)) → ℂ)
    (b : (Fin (n+1) → Fin (sectors.d cylinders i)) → ℂ) (v : Fin (sectors.d cylinders i) → ℂ) :
    star (tensorVector (sectors.d cylinders i) n v a) ⬝ᵥ (symmetricLaws.powerEval sectors twistLaws i
      (n+1) f).mulVec b =
    star a ⬝ᵥ ((symmetricLaws.singleDiagrams sectors twistLaws i n resolution₁ resolution₂).transfer false true
      (resolution₂.decomposition.operator cylinders resolution₁.decomposition (symmetricLaws.dualizePowerOutput
        sectors i n f))).mulVec (productVector b (star v)) := by
  rw [symmetricLaws.single_transfer_dualizeFirstOutput]
  exact dualizeFirstIndex_vector _ _ _ a b v

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
