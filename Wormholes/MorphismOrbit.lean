module

public import Wormholes.ProjectorPermutation

/-!
# Removing the first strand against an arbitrary tail arrow

The trace recurrence for powers admits a version in the full completed
arrow space. Only the second entry needs to be a permutation of the
projection ket. This permits contraction against unrelated endomorphisms.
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


namespace BoundaryOps.Permutations

variable {boundaryOps : BoundaryOps kets} (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
  PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
  (T : boundaryOps.Permutations A) (postLaws : boundaryOps.PostLaws)

include postLaws

theorem act_tail_tensor (a : bordisms.HSHom partitionFunction A A) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : bordisms.HSHom partitionFunction (disjointUnion.powerObj spatial A n)
      (disjointUnion.powerObj spatial A n)) :
    T.act ketBoundaryIsos partitionFunction (n+1) (permTail σ) (disjointUnion.tensor partitionFunction A A
      _ _ a x) =
      disjointUnion.tensor partitionFunction A A _ _ a (T.act ketBoundaryIsos partitionFunction n σ x) := by
  rw [act, T.tail]
  exact (ketBoundaryIsos.postUnitary_tensor partitionFunction (boundaryOps.ident A) (T.reorder n σ)
    (postLaws.pair _ _) a x).trans (by rw [ketBoundaryIsos.postUnitary_id partitionFunction _ postLaws.ident]; rfl)

theorem act_inv_inner (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x y : bordisms.HSHom partitionFunction (disjointUnion.powerObj spatial A n)
      (disjointUnion.powerObj spatial A n)) :
    inner ℂ x (T.act ketBoundaryIsos partitionFunction n σ⁻¹ y) = inner ℂ (T.act ketBoundaryIsos
      partitionFunction n σ x) y := by
  have h := (T.act ketBoundaryIsos partitionFunction n σ).inner_map_map x (T.act ketBoundaryIsos
    partitionFunction n σ⁻¹ y)
  rw [← T.act_mul ketBoundaryIsos partitionFunction postLaws, mul_inv_cancel,
    T.act_one ketBoundaryIsos partitionFunction postLaws] at h
  exact h.symm

variable {ketBoundaryIsos} {gluing : boundaryOps.Gluing} (co : ketBoundaryIsos.Coherent gluing)
  (ht : boundaryOps.TraceSwap)
  (hc : boundaryOps.SwapCoherence) (h : ketBoundaryIsos.DualityAndSymmetry) {leftFamily :
    bordisms.LeftFamily partitionFunction A A}
  (hp : IsProjector partitionFunction traceFolds leftFamily) (a : bordisms.HSHom partitionFunction A A)
    (ha : regularL partitionFunction traceFolds a = leftFamily)
  (e : ℂ) (he : ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.twist A) a = e • a)

include co ht hc h hp ha he

theorem insert_tail_inner (n : ℕ) (j : Fin (n+1)) (σ : Equiv.Perm (Fin (n+1)))
    (x : bordisms.HSHom partitionFunction (disjointUnion.powerObj spatial A (n+1))
      (disjointUnion.powerObj spatial A (n+1))) :
    inner ℂ (disjointUnion.tensor partitionFunction A A _ _ a x)
      (T.act ketBoundaryIsos partitionFunction (n+2) (Equiv.Perm.decomposeFin.symm (j.succ, σ))
        (disjointUnion.tensorPower spatial a (n+2))) =
      e * inner ℂ x (T.act ketBoundaryIsos partitionFunction (n+1) σ (disjointUnion.tensorPower spatial a
        (n+1))) := by
  let τ : Equiv.Perm (Fin (n+1)) := Equiv.swap 0 j
  rw [decomposeFin_insert, T.act_mul ketBoundaryIsos partitionFunction postLaws,
    T.act_mul ketBoundaryIsos partitionFunction postLaws, T.act_mul ketBoundaryIsos partitionFunction postLaws]
  erw [T.act_inv_inner ketBoundaryIsos partitionFunction postLaws (n+2) (permTail τ)]
  erw [← T.act_mul ketBoundaryIsos partitionFunction postLaws (n+2) (permTail τ) (permTail σ)
    (disjointUnion.tensorPower spatial a (n+2)),
    ← permTail_mul, T.act_front, T.act_tail_tensor ketBoundaryIsos partitionFunction postLaws,
      T.act_tail ketBoundaryIsos partitionFunction postLaws]
  have hfix := ketBoundaryIsos.legL_fixes_permutation partitionFunction traceFolds co.gluing hp a ha n (τ * σ)
    (T.reorder (n+1) (τ * σ)) (T.natural co postLaws (n+1) (τ * σ))
  let y := T.act ketBoundaryIsos partitionFunction (n+1) (τ * σ) (disjointUnion.tensorPower spatial a (n+1))
  refine (ketBoundaryIsos.tensor_swap_inner_projector partitionFunction traceFolds (boundaryOps.frontSwap A
    (disjointUnion.powerObj spatial A n))
    (h.swap_gram gluing ht hc) hp ha e he (T.act ketBoundaryIsos partitionFunction (n+1) τ x) y).trans ?_
  refine (congrArg (fun v => e * inner ℂ (T.act ketBoundaryIsos partitionFunction (n+1) τ x) v) hfix).trans ?_
  change e * inner ℂ (T.act ketBoundaryIsos partitionFunction (n+1) τ x)
    (T.act ketBoundaryIsos partitionFunction (n+1) (τ*σ) (disjointUnion.tensorPower spatial a (n+1))) = _
  rw [T.act_mul ketBoundaryIsos partitionFunction postLaws]
  exact congrArg (e * ·) ((T.act ketBoundaryIsos partitionFunction (n+1) τ).inner_map_map _ _)

theorem tensor_inner_permutation (n : ℕ) (j : Fin (n+1)) (σ : Equiv.Perm (Fin n))
    (x : bordisms.HSHom partitionFunction (disjointUnion.powerObj spatial A n)
      (disjointUnion.powerObj spatial A n)) :
    inner ℂ (disjointUnion.tensor partitionFunction A A _ _ a x)
      (T.act ketBoundaryIsos partitionFunction (n+1) (Equiv.Perm.decomposeFin.symm (j,σ))
        (disjointUnion.tensorPower spatial a (n+1))) =
      (if j = 0 then inner ℂ a a else e) *
        inner ℂ x (T.act ketBoundaryIsos partitionFunction n σ (disjointUnion.tensorPower spatial a n)) := by
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [ite_eq_left rfl]
    change inner ℂ _ (T.act ketBoundaryIsos partitionFunction (n+1) (permTail σ)
      (disjointUnion.tensorPower spatial a (n+1))) = _
    rw [T.act_tail ketBoundaryIsos partitionFunction postLaws]
    exact disjointUnion.tensor_inner partitionFunction _ _ _ _
  · rw [ite_eq_right (Fin.succ_ne_zero j)]
    cases n with
    | zero => exact Fin.elim0 j
    | succ n => exact T.insert_tail_inner partitionFunction traceFolds postLaws co ht hc h hp a ha e he n j σ x

end BoundaryOps.Permutations
end Wormholes.TracePairingData
