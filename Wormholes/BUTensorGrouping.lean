module

public import Wormholes.BUSums
public import Wormholes.PartialComposition
public import Wormholes.LpSigma

/-!
# Grouping the regular spaces of disjoint unions

Partial duality in each factor identifies a Hilbert sum indexed by pairs with
an iterated Hilbert sum in either order. This works for arbitrary index
types without a finiteness or countability restriction.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes.TracePairingData.BUSum

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

private theorem lpNormSquare {α : Type*} {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] (x : lp E 2) :
    ‖x‖ ^ 2 = ∑' a, ‖x a‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x

/-- Change the index of a Hilbert sum and apply a unitary to each coordinate. -/
def lpReindexUnitary {ι κ : Type*} {E : ι → Type*} {F : κ → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℂ (F k)]
    (e : κ ≃ ι) (T : ∀ k, E (e k) ≃ₗᵢ[ℂ] F k) : lp E 2 ≃ₗᵢ[ℂ] lp F 2 where
  toFun x := ⟨fun k => T k (x (e k)), by
    apply memℓp_gen
    simp only [LinearIsometryEquiv.norm_map]
    exact e.summable_iff.mpr ((lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal))⟩
  invFun y := ⟨Equiv.piCongrLeft E e (fun k => (T k).symm (y k)), by
    apply memℓp_gen
    apply e.summable_iff.mp
    change Summable (fun k => ‖Equiv.piCongrLeft E e (fun j => (T j).symm (y j)) (e k)‖ ^
      (2 : ENNReal).toReal)
    simp only [Equiv.piCongrLeft_apply_apply, LinearIsometryEquiv.norm_map]
    exact (lp.memℓp y).summable (by norm_num)⟩
  left_inv x := by
    apply lp.ext
    funext i
    obtain ⟨k, rfl⟩ := e.surjective i
    change Equiv.piCongrLeft E e (fun j => (T j).symm (T j (x (e j)))) (e k) = x (e k)
    rw [Equiv.piCongrLeft_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  right_inv y := by
    apply lp.ext
    funext k
    change T k (Equiv.piCongrLeft E e (fun j => (T j).symm (y j)) (e k)) = y k
    rw [Equiv.piCongrLeft_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  map_add' x y := lp.ext (funext fun k => (T k).map_add (x (e k)) (y (e k)))
  map_smul' c x := lp.ext (funext fun k => (T k).map_smul c (x (e k)))
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [lpNormSquare, lpNormSquare]
    change (∑' k, ‖T k (x (e k))‖ ^ 2) = ∑' i, ‖x i‖ ^ 2
    simp only [LinearIsometryEquiv.norm_map]
    exact e.tsum_eq (fun i => ‖x i‖ ^ 2)

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {disjointUnion :
    bordisms.TensorData}

/-- Disjoint union of each pair of summands. -/
abbrev tensor (disjointUnion : bordisms.TensorData) (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    BUSum.{w} bordisms partitionFunction traceFolds where
  Index := X.Index × Y.Index
  summand ij := disjointUnion.obj (X.summand ij.1) (Y.summand ij.2)

variable (partialComposition : disjointUnion.PartialComposition) (X Y : BUSum.{w} bordisms partitionFunction
  traceFolds) (A : Obj)

/-- Group by the second summand, rotating that boundary to the incoming side. -/
def groupL : (tensor disjointUnion X Y).overlapSpace A ≃ₗᵢ[ℂ] lp (fun j : Y.Index => X.overlapSpace
    (partialComposition.inputWithRightDual A (Y.summand j))) 2 :=
  (lpReindexUnitary
    (E := fun p : X.Index × Y.Index => bordisms.HSHom partitionFunction A (disjointUnion.obj (X.summand p.1)
      (Y.summand p.2)))
    (F := fun p : Σ _ : Y.Index, X.Index => bordisms.HSHom partitionFunction
      (partialComposition.inputWithRightDual A (Y.summand p.1)) (X.summand p.2))
    ((Equiv.sigmaEquivProd Y.Index X.Index).trans (Equiv.prodComm _ _))
    (fun p => partialComposition.rightOutputUnitary partitionFunction A (X.summand p.2) (Y.summand p.1))).trans
      (lpSigma (fun p : Σ _ : Y.Index, X.Index =>
        bordisms.HSHom partitionFunction (partialComposition.inputWithRightDual A (Y.summand p.1))
          (X.summand p.2))).symm

/-- Group by the first summand, rotating that boundary to the incoming side. -/
def groupR : (tensor disjointUnion X Y).overlapSpace A ≃ₗᵢ[ℂ] lp (fun i : X.Index => Y.overlapSpace
    (partialComposition.inputWithLeftDual A (X.summand i))) 2 :=
  (lpReindexUnitary
    (E := fun p : X.Index × Y.Index => bordisms.HSHom partitionFunction A (disjointUnion.obj (X.summand p.1)
      (Y.summand p.2)))
    (F := fun p : Σ _ : X.Index, Y.Index => bordisms.HSHom partitionFunction
      (partialComposition.inputWithLeftDual A (X.summand p.1)) (Y.summand p.2))
    (Equiv.sigmaEquivProd X.Index Y.Index)
    (fun p => partialComposition.leftOutputUnitary partitionFunction A (X.summand p.1) (Y.summand p.2))).trans
      (lpSigma (fun p : Σ _ : X.Index, Y.Index =>
        bordisms.HSHom partitionFunction (partialComposition.inputWithLeftDual A (X.summand p.1))
          (Y.summand p.2))).symm

theorem groupL_apply (x : (tensor disjointUnion X Y).overlapSpace A) (i : X.Index) (j : Y.Index) :
    groupL partialComposition X Y A x j i = partialComposition.rightOutputUnitary partitionFunction A
      (X.summand i) (Y.summand j) (x (i,j)) := rfl

theorem groupR_apply (x : (tensor disjointUnion X Y).overlapSpace A) (i : X.Index) (j : Y.Index) :
    groupR partialComposition X Y A x i j = partialComposition.leftOutputUnitary partitionFunction A
      (X.summand i) (Y.summand j) (x (i,j)) := rfl

theorem groupL_symm_apply (x : lp (fun j : Y.Index => X.overlapSpace (partialComposition.inputWithRightDual A
    (Y.summand j))) 2)
    (i : X.Index) (j : Y.Index) :
    (groupL partialComposition X Y A).symm x (i,j) = (partialComposition.rightOutputUnitary partitionFunction A
      (X.summand i) (Y.summand j)).symm (x j i) := by
  apply (partialComposition.rightOutputUnitary partitionFunction A (X.summand i) (Y.summand j)).injective
  rw [← groupL_apply partialComposition X Y A, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem groupR_symm_apply (x : lp (fun i : X.Index => Y.overlapSpace (partialComposition.inputWithLeftDual A
    (X.summand i))) 2)
    (i : X.Index) (j : Y.Index) :
    (groupR partialComposition X Y A).symm x (i,j) = (partialComposition.leftOutputUnitary partitionFunction A
      (X.summand i) (Y.summand j)).symm (x i j) := by
  apply (partialComposition.leftOutputUnitary partitionFunction A (X.summand i) (Y.summand j)).injective
  rw [← groupR_apply partialComposition X Y A, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem groupL_single (i : X.Index) (j : Y.Index)
    (x : bordisms.HSHom partitionFunction A (disjointUnion.obj (X.summand i) (Y.summand j))) :
    groupL partialComposition X Y A (lp.single 2 (i,j) x) =
      lp.single 2 j (lp.single 2 i (partialComposition.rightOutputUnitary partitionFunction A (X.summand i)
        (Y.summand j) x)) := by
  apply lp.ext
  funext b
  apply lp.ext
  funext a
  rw [groupL_apply]
  by_cases hb : b = j
  · subst b
    rw [lp.single_apply_self 2 j]
    by_cases ha : a = i
    · subst a
      rw [lp.single_apply_self, lp.single_apply_self]
    · have hn : (a,j) ≠ (i,j) := fun h => ha (congrArg Prod.fst h)
      rw [lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ ha, map_zero]
  · have hn : (a,b) ≠ (i,j) := fun h => hb (congrArg Prod.snd h)
    rw [lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ hb, map_zero]
    rfl

theorem groupR_single (i : X.Index) (j : Y.Index)
    (x : bordisms.HSHom partitionFunction A (disjointUnion.obj (X.summand i) (Y.summand j))) :
    groupR partialComposition X Y A (lp.single 2 (i,j) x) =
      lp.single 2 i (lp.single 2 j (partialComposition.leftOutputUnitary partitionFunction A (X.summand i)
        (Y.summand j) x)) := by
  apply lp.ext
  funext a
  apply lp.ext
  funext b
  rw [groupR_apply]
  by_cases ha : a = i
  · subst a
    rw [lp.single_apply_self 2 i]
    by_cases hb : b = j
    · subst b
      rw [lp.single_apply_self, lp.single_apply_self]
    · have hn : (i,b) ≠ (i,j) := fun h => hb (congrArg Prod.snd h)
      rw [lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ hb, map_zero]
  · have hn : (a,b) ≠ (i,j) := fun h => ha (congrArg Prod.fst h)
    rw [lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ ha, map_zero]
    rfl

end Wormholes.TracePairingData.BUSum
