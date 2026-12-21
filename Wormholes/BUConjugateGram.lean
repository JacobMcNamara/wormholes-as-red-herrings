module

public import Wormholes.BUConjugateSewing

/-!
# Inner products of conjugate kets

On endomorphisms, taking the dagger and then the transpose gives
geometric conjugation. Cutting off a cylinder and moving a factor
across the inner product reduces the general case to this one.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
  {A B : Obj}

theorem conjugate_end_inner (a b : bordisms.Hom A A) :
    inner ℂ (bordisms.ket partitionFunction (symmetricLaws.glue.conj a)) (bordisms.ket partitionFunction
      (symmetricLaws.glue.conj b)) =
      star (inner ℂ (bordisms.ket partitionFunction a) (bordisms.ket partitionFunction b)) := by
  have h := (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction A).inner_map_map
    (bordisms.dagger partitionFunction (bordisms.ket partitionFunction a)) (bordisms.dagger partitionFunction
      (bordisms.ket partitionFunction b))
  rw [bordisms.dagger_inner, bordisms.dagger_ket, bordisms.dagger_ket,
    symmetricLaws.ketBoundaryIsos.transposeEnd_ket partitionFunction symmetricLaws.glue,
    symmetricLaws.ketBoundaryIsos.transposeEnd_ket partitionFunction symmetricLaws.glue, bordisms.invol,
      bordisms.invol] at h
  exact h

include unitorLaws traceFolds

/-- Moving the outgoing factor by the adjoint reduces both sides to
pairings of endomorphisms of the incoming boundary. -/
theorem conjugate_comp_inner (a : bordisms.Hom A A) (f g : bordisms.Hom A B) :
    inner ℂ (bordisms.ket partitionFunction (symmetricLaws.glue.conj (bordisms.comp f a)))
      (bordisms.ket partitionFunction (symmetricLaws.glue.conj g)) =
      star (inner ℂ (bordisms.ket partitionFunction (bordisms.comp f a))
        (bordisms.ket partitionFunction g)) := by
  rw [conjugate_comp_ket symmetricLaws unitorLaws partitionFunction
    traceFolds, ← ContinuousLinearMap.adjoint_inner_right,
    compose_adjoint, ← conjugate_dagger_ket symmetricLaws unitorLaws partitionFunction
      traceFolds, ← conjugate_comp_ket symmetricLaws unitorLaws partitionFunction traceFolds,
    conjugate_end_inner, bordisms.overlap, bordisms.overlap, bordisms.tracePairing_left]

/-- Geometric conjugation complex-conjugates the overlap of arbitrary kets. -/
theorem conjugate_inner (f g : bordisms.Hom A B) :
    inner ℂ (bordisms.ket partitionFunction (symmetricLaws.glue.conj f)) (bordisms.ket partitionFunction
      (symmetricLaws.glue.conj g)) =
      star (inner ℂ (bordisms.ket partitionFunction f) (bordisms.ket partitionFunction g)) := by
  obtain ⟨t, ht, b, hb⟩ := cylinders.cut (bordisms.dag f)
  have hc := congrArg bordisms.dag hb
  rw [bordisms.reverse, cylinders.self _ _ ht, bordisms.invol] at hc
  rw [← hc, conjugate_comp_inner symmetricLaws unitorLaws partitionFunction traceFolds]

/-- The map N ↦ (N̄)† preserves the inner product of kets. -/
theorem daggerConjugate_inner (f g : bordisms.Hom A B) :
    inner ℂ (bordisms.ket partitionFunction (bordisms.dag (symmetricLaws.glue.conj f)))
      (bordisms.ket partitionFunction (bordisms.dag (symmetricLaws.glue.conj g))) =
      inner ℂ (bordisms.ket partitionFunction f) (bordisms.ket partitionFunction g) := by
  rw [← bordisms.dagger_ket, ← bordisms.dagger_ket, bordisms.dagger_inner, conjugate_inner symmetricLaws
    unitorLaws partitionFunction traceFolds, star_star]

end Wormholes.TracePairingData.CBU
