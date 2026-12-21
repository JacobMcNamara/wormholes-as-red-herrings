module

public import Wormholes.TensorWords
public import Wormholes.FrontNaturality
public import Wormholes.PermutationInduction

/-!
# Reordering a repeated boundary

It suffices to specify how boundary permutations compose, extend by
an initial identity, and exchange the first two components. Naturality
for any word then follows from the gluing identities for two factors.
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

/-- Source identifications for the disjoint union of repeated copies of A. -/
structure Permutations (boundaryOps : BoundaryOps kets) (A : Obj) where
  reorder : ∀ n : ℕ, Equiv.Perm (Fin n) → boundaryOps.Iso (disjointUnion.powerObj spatial A n)
    (disjointUnion.powerObj spatial A n)
  one : ∀ n, reorder n 1 = boundaryOps.ident (disjointUnion.powerObj spatial A n)
  mul : ∀ n σ τ, reorder n (σ * τ) = boundaryOps.comp (reorder n σ) (reorder n τ)
  tail : ∀ n σ, reorder (n+1) (permTail σ) = boundaryOps.pair (boundaryOps.ident A) (reorder n σ)
  front : ∀ n, reorder (n+2) (Equiv.swap 0 1) = boundaryOps.frontSwap A (disjointUnion.powerObj spatial A n)

namespace Permutations
variable {ketBoundaryIsos : boundaryOps.KetBoundaryIsos} {gluing : boundaryOps.Gluing}
  (co : ketBoundaryIsos.Coherent gluing) (postLaws : boundaryOps.PostLaws)
    (T : boundaryOps.Permutations A)

include co postLaws

theorem tail_natural {X : Obj} (v : boundaryOps.Iso B B) (f : bordisms.Hom A A) (b c : bordisms.Hom B B)
    (hv : ∀ r : bordisms.Hom B B, boundaryOps.post v (bordisms.comp b r) = bordisms.comp c (boundaryOps.post
      v r))
    (x : bordisms.Hom X (disjointUnion.obj A B)) :
    boundaryOps.post (boundaryOps.pair (boundaryOps.ident A) v) (bordisms.comp (disjointUnion.pair f b) x) =
      bordisms.comp (disjointUnion.pair f c) (boundaryOps.post (boundaryOps.pair (boundaryOps.ident A) v)
        x) := by
  obtain ⟨t, _, y, rfl⟩ := co.naturality.cut_pair x
  rw [← bordisms.assoc, ← disjointUnion.interchange, ← gluing.post_comp, postLaws.pair, postLaws.ident,
    hv, disjointUnion.interchange, bordisms.assoc, ← gluing.post_comp, postLaws.pair, postLaws.ident]

theorem natural : ∀ n (σ : Equiv.Perm (Fin n)) (f : Fin n → bordisms.Hom A A)
    (x : bordisms.Hom (disjointUnion.powerObj spatial A n) (disjointUnion.powerObj spatial A n)),
    boundaryOps.post (T.reorder n σ) (bordisms.comp (disjointUnion.word spatial A n f) x) =
      bordisms.comp (disjointUnion.word spatial A n (f ∘ σ.symm)) (boundaryOps.post (T.reorder n σ) x) := by
  apply permutation_induction (fun n σ => ∀ (f : Fin n → bordisms.Hom A A)
    (x : bordisms.Hom (disjointUnion.powerObj spatial A n) (disjointUnion.powerObj spatial A n)),
    boundaryOps.post (T.reorder n σ) (bordisms.comp (disjointUnion.word spatial A n f) x) =
      bordisms.comp (disjointUnion.word spatial A n (f ∘ σ.symm)) (boundaryOps.post (T.reorder n σ) x))
  · intro n f x
    rw [T.one, postLaws.ident, postLaws.ident]
    rfl
  · intro n σ τ hσ hτ f x
    rw [T.mul, postLaws.comp, hτ, hσ, postLaws.comp]
    rfl
  · intro n σ hσ f x
    have h0 : (permTail σ).symm 0 = 0 := by
      change (permTail σ)⁻¹ 0 = 0
      rw [← permTail_inv, permTail_apply_zero]
    erw [T.tail, TensorData.word, TensorData.word, Function.comp_apply, h0]
    have he : (fun k : Fin n => (f ∘ (permTail σ).symm) k.succ) =
        (fun j => f j.succ) ∘ σ.symm := permute_tail_word σ f
    erw [he]
    exact tail_natural co postLaws _ _ _ _ (hσ (fun j => f j.succ)) x
  · intro n f x
    let s : Equiv.Perm (Fin (n+2)) := Equiv.swap 0 1
    have h0 : (f ∘ s.symm) 0 = f 1 := by simp [s]
    have h1 : (f ∘ s.symm) (Fin.succ 0) = f 0 := by simp [s]
    have he : (fun k : Fin n => (f ∘ s.symm) k.succ.succ) =
        (fun k => f k.succ.succ) := permute_front_word f
    erw [T.front, TensorData.word, TensorData.word, TensorData.word, TensorData.word, h0, h1, he,
      Fin.succ_zero_eq_one]
    exact postLaws.front_natural co _ _ _ x

end Permutations
end BoundaryOps
end Wormholes.TracePairingData
