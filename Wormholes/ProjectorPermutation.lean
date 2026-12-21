module

public import Wormholes.BoundaryPermutations
public import Wormholes.TensorWordNaturality
public import Wormholes.ParityOrbit
public import Wormholes.SwapContraction
public import Wormholes.IntrinsicParity
public import Wormholes.IntegralSectorDimensions

/-!
# The symmetry (9.7) on powers of a simple object

Starting with a minimal projector representing μ, take the orbit of
its tensor powers under permutations. A transposition contributes
the parity of μ in the contraction. In `PermutationOrbit.ofParity`
we multiply the permutation action by the sign character for odd μ.
This is the symmetry on μ_b in (9.7). The resulting inner products
give the permutation formula used to prove (9.8).
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}

namespace BoundaryOps
variable {boundaryOps : BoundaryOps kets} (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
  PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

namespace Permutations

variable (T : boundaryOps.Permutations A) (postLaws : boundaryOps.PostLaws)

/-- Postcomposition on the space of endomorphisms of the repeated boundary. -/
def act (n : ℕ) (σ : Equiv.Perm (Fin n)) :=
  ketBoundaryIsos.postUnitary partitionFunction (disjointUnion.powerObj spatial A n) (T.reorder n σ)

include postLaws in
theorem act_one (n : ℕ) (x : bordisms.HSHom partitionFunction (disjointUnion.powerObj spatial A n)
    (disjointUnion.powerObj spatial A n)) :
    T.act ketBoundaryIsos partitionFunction n 1 x = x := by
  rw [act, T.one]
  exact ketBoundaryIsos.postUnitary_id partitionFunction _ postLaws.ident x

include postLaws in
theorem act_mul (n : ℕ) (σ τ : Equiv.Perm (Fin n))
    (x : bordisms.HSHom partitionFunction (disjointUnion.powerObj spatial A n)
      (disjointUnion.powerObj spatial A n)) :
    T.act ketBoundaryIsos partitionFunction n (σ * τ) x = T.act ketBoundaryIsos partitionFunction n σ
      (T.act ketBoundaryIsos partitionFunction n τ x) := by
  rw [act, T.mul]
  exact ketBoundaryIsos.postUnitary_mul partitionFunction _ _ _ (postLaws.comp _ _) x

include postLaws in
theorem act_tail (a : bordisms.HSHom partitionFunction A A) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    T.act ketBoundaryIsos partitionFunction (n+1) (permTail σ) (disjointUnion.tensorPower spatial a (n+1)) =
      disjointUnion.tensor partitionFunction A A _ _ a (T.act ketBoundaryIsos partitionFunction n σ
        (disjointUnion.tensorPower spatial a n)) := by
  rw [act, T.tail]
  exact (ketBoundaryIsos.postUnitary_tensor partitionFunction (boundaryOps.ident A) (T.reorder n σ)
    (postLaws.pair _ _) a (disjointUnion.tensorPower spatial a n)).trans
      (by rw [ketBoundaryIsos.postUnitary_id partitionFunction _ postLaws.ident]; rfl)

theorem act_front (n : ℕ) (u : bordisms.HSHom partitionFunction (disjointUnion.powerObj spatial A (n+2))
    (disjointUnion.powerObj spatial A (n+2))) :
    T.act ketBoundaryIsos partitionFunction (n+2) (Equiv.swap 0 1) u =
      ketBoundaryIsos.postUnitary partitionFunction _ (boundaryOps.frontSwap A (disjointUnion.powerObj spatial
        A n)) u := by
  rw [act, T.front]
  rfl

include postLaws in
theorem fixed (a : bordisms.HSHom partitionFunction A A) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    inner ℂ (disjointUnion.tensorPower spatial a (n+1)) (T.act ketBoundaryIsos partitionFunction (n+1)
      (permTail σ) (disjointUnion.tensorPower spatial a (n+1))) =
      ((‖a‖ ^ 2 : ℝ) : ℂ) * inner ℂ (disjointUnion.tensorPower spatial a n)
        (T.act ketBoundaryIsos partitionFunction n σ (disjointUnion.tensorPower spatial a n)) := by
  rw [T.act_tail ketBoundaryIsos partitionFunction postLaws]
  refine (disjointUnion.tensor_inner partitionFunction a a (disjointUnion.tensorPower spatial a n)
    (T.act ketBoundaryIsos partitionFunction n σ (disjointUnion.tensorPower spatial a n))).trans ?_
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

variable {ketBoundaryIsos} {gluing : boundaryOps.Gluing} (co : ketBoundaryIsos.Coherent gluing)
  (ht : boundaryOps.TraceSwap)
  (hc : boundaryOps.SwapCoherence) (h : ketBoundaryIsos.DualityAndSymmetry)

include T postLaws co ht hc h

theorem cross {leftFamily : bordisms.LeftFamily partitionFunction A A} (hp : IsProjector partitionFunction
    traceFolds leftFamily)
    (a : bordisms.HSHom partitionFunction A A) (ha : regularL partitionFunction traceFolds a = leftFamily)
    (e : ℂ) (he : ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.twist A) a = e • a)
    (n : ℕ) (τ σ : Equiv.Perm (Fin (n+1))) :
    inner ℂ (T.act ketBoundaryIsos partitionFunction (n+2) (permTail τ) (disjointUnion.tensorPower spatial a
      (n+2)))
      (T.act ketBoundaryIsos partitionFunction (n+2) (Equiv.swap 0 1)
        (T.act ketBoundaryIsos partitionFunction (n+2) (permTail σ) (disjointUnion.tensorPower spatial a
          (n+2)))) =
      e * inner ℂ (T.act ketBoundaryIsos partitionFunction (n+1) τ (disjointUnion.tensorPower spatial a (n+1)))
        (T.act ketBoundaryIsos partitionFunction (n+1) σ (disjointUnion.tensorPower spatial a (n+1))) := by
  rw [T.act_front, T.act_tail ketBoundaryIsos partitionFunction postLaws,
    T.act_tail ketBoundaryIsos partitionFunction postLaws]
  have hfix := ketBoundaryIsos.legL_fixes_permutation partitionFunction traceFolds co.gluing hp a ha n σ
    (T.reorder (n+1) σ) (T.natural co postLaws (n+1) σ)
  let x := T.act ketBoundaryIsos partitionFunction (n+1) τ (disjointUnion.tensorPower spatial a (n+1))
  let y := T.act ketBoundaryIsos partitionFunction (n+1) σ (disjointUnion.tensorPower spatial a (n+1))
  refine (ketBoundaryIsos.tensor_swap_inner_projector partitionFunction traceFolds (boundaryOps.frontSwap A
    (disjointUnion.powerObj spatial A n))
    (h.swap_gram gluing ht hc) hp ha e he x y).trans ?_
  exact congrArg (fun v => e * inner ℂ x v) hfix

/-- The empty trace, fixed-strand and crossing laws hold after parity correction. -/
theorem orbit {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (hp : MinimalProjector partitionFunction traceFolds leftFamily)
    (a : bordisms.HSHom partitionFunction A A) (ha : regularL partitionFunction traceFolds a = leftFamily) :
    Nonempty (PermutationOrbit
      (fun n => bordisms.HSHom partitionFunction (disjointUnion.powerObj spatial A n)
        (disjointUnion.powerObj spatial A n)) (‖a‖ ^ 2)) := by
  obtain ⟨e, he, htw⟩ := ketBoundaryIsos.sector_twist partitionFunction gluing traceFolds (hc.invol A)
    (hc.twist_comp A) hp a ha
  exact ⟨PermutationOrbit.ofParity _ _ e he (T.act ketBoundaryIsos partitionFunction)
    (T.act_one ketBoundaryIsos partitionFunction postLaws)
    (T.act_mul ketBoundaryIsos partitionFunction postLaws) (disjointUnion.tensorPower spatial a)
      (spatial.emptyKet_norm partitionFunction)
    (T.fixed ketBoundaryIsos partitionFunction postLaws a) (T.cross partitionFunction traceFolds postLaws
      co ht hc h hp.1 a ha e htw)⟩

/-- Permutation Gram data are constructed on the source regular spaces. -/
theorem permutationKets {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (hp : MinimalProjector partitionFunction traceFolds leftFamily)
    (a : bordisms.HSHom partitionFunction A A) (ha : regularL partitionFunction traceFolds a = leftFamily) :
    Nonempty (bordisms.PermutationKets partitionFunction (‖a‖ ^ 2)) := by
  obtain ⟨O⟩ := T.orbit partitionFunction traceFolds postLaws co ht hc h hp a ha
  exact ⟨⟨disjointUnion.powerObj spatial A, fun n σ => O.act n σ (O.vec n), O.trace,
    O.trace_empty, O.insert, O.gram⟩⟩

end Permutations
end BoundaryOps
end Wormholes.TracePairingData
