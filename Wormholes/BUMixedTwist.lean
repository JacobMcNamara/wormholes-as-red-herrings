module

public import Wormholes.LeftContraction
public import Wormholes.PositiveCorner

/-!
# Twist naturality between different boundaries

A swap closes the four arrows of an alternating cycle. Cutting the
cycle on the other side of the swap moves the twist across a single
arrow. Testing the two resulting composites against their daggers proves
equality in the separated Hilbert space. The nonvanishing of the dagger
product then removes the last test arrow.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds)
  {X A B : Obj}

include symmetricLaws

/-- Compute the closed cycle first with the swap at B, then with the swap at A. -/
theorem mixedTwist_close (f : bordisms.Hom A B) (g : bordisms.Hom B A) (h : bordisms.Hom A B)
    (k : bordisms.Hom B A) :
    bordisms.bordismTrace (bordisms.comp (bordisms.comp (boundaryOps.post (boundaryOps.twist B) f) g)
      (bordisms.comp h k)) =
      bordisms.bordismTrace (bordisms.comp (bordisms.comp f (boundaryOps.post (boundaryOps.twist A) g))
        (bordisms.comp h k)) := by
  rw [symmetricLaws.glue.post_comp, ← symmetricLaws.swaps.trace_pair_swap symmetricLaws.trace,
    disjointUnion.interchange, symmetricLaws.coherent.swap, bordisms.cyclic,
      symmetricLaws.glue.post_comp, ← disjointUnion.interchange,
    symmetricLaws.swaps.trace_pair_swap symmetricLaws.trace, ← symmetricLaws.glue.post_comp,
    ← bordisms.assoc (bordisms.comp (boundaryOps.post (boundaryOps.twist A) g) h) k f, bordisms.cyclic f]
  simp only [bordisms.assoc]

/-- For f : A ⟶ B and g : B ⟶ A the twist can be moved from one
boundary of the composite to the other in the ket. -/
theorem ket_comp_twist_eq_twist_comp (f : bordisms.Hom A B) (g : bordisms.Hom B A) :
    bordisms.ket partitionFunction (bordisms.comp (boundaryOps.post (boundaryOps.twist B) f) g) =
      bordisms.ket partitionFunction (bordisms.comp f (boundaryOps.post (boundaryOps.twist A) g)) := by
  have he (h : bordisms.Hom A B) (k : bordisms.Hom B A) :
      inner ℂ (bordisms.ket partitionFunction (bordisms.comp h k)) (bordisms.ket partitionFunction
        (bordisms.comp (boundaryOps.post (boundaryOps.twist B) f) g)) =
        inner ℂ (bordisms.ket partitionFunction (bordisms.comp h k)) (bordisms.ket partitionFunction
          (bordisms.comp f (boundaryOps.post (boundaryOps.twist A) g))) := by
    rw [bordisms.overlap, bordisms.overlap, TracePairingData.tracePairing, TracePairingData.tracePairing,
      bordisms.reverse,
      bordisms.cyclic _ (bordisms.comp (bordisms.dag k) (bordisms.dag h)),
      bordisms.cyclic _ (bordisms.comp (bordisms.dag k) (bordisms.dag h)), mixedTwist_close symmetricLaws]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, he, he, sub_self, sub_self, sub_self]

include traceFolds in
/-- The output twist and input twist represent the same ket. -/
theorem mixedTwist_ket (f : bordisms.Hom A B) :
    bordisms.ket partitionFunction (boundaryOps.post (boundaryOps.twist B) f) = bordisms.ket partitionFunction
      (boundaryOps.pre (boundaryOps.twist A) f) := by
  have he (g : bordisms.Hom B A) :
      compose partitionFunction traceFolds _ _ _ (bordisms.ket partitionFunction (boundaryOps.post
        (boundaryOps.twist B) f) - bordisms.ket partitionFunction (boundaryOps.pre (boundaryOps.twist A) f))
        (bordisms.ket partitionFunction g) = 0 := by
    have hs := symmetricLaws.ketBoundaryIsos.postUnitary_dagger_compose partitionFunction traceFolds
      symmetricLaws.glue (boundaryOps.twist A)
      (bordisms.ket partitionFunction (bordisms.dag f)) (bordisms.ket partitionFunction (boundaryOps.post
        (boundaryOps.twist A) g))
    rw [symmetricLaws.ketBoundaryIsos.postUnitary_ket, symmetricLaws.ketBoundaryIsos.postUnitary_ket,
      symmetricLaws.swaps.invol,
      bordisms.dagger_ket, bordisms.dagger_ket, bordisms.invol, compose_ket, compose_ket] at hs
    rw [map_sub, sub_apply, compose_ket, compose_ket, ket_comp_twist_eq_twist_comp symmetricLaws,
      BoundaryOps.pre,
      hs, sub_self]
  apply sub_eq_zero.mp
  by_contra hn
  apply compose_dagger_self_ne_zero partitionFunction traceFolds cylinders _ hn
  rw [map_sub (bordisms.dagger partitionFunction), bordisms.dagger_ket, bordisms.dagger_ket, map_sub, he,
    he, sub_self]

/-- Naturality for arbitrary completed arrows with any auxiliary source. -/
theorem mixedTwist_compose (f : bordisms.HSHom partitionFunction A B) (x : bordisms.HSHom partitionFunction
    X A) :
    symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.twist B)
      (compose partitionFunction traceFolds _ _ _ f x) =
      compose partitionFunction traceFolds _ _ _ f (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction
        X (boundaryOps.twist A) x) := by
  induction f using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd f g hf hg => simp only [map_add, add_apply, hf, hg]
  | hsmul c f hf => simp only [map_smul, smul_apply, hf]
  | hket f =>
    have hs := symmetricLaws.ketBoundaryIsos.postUnitary_dagger_compose partitionFunction traceFolds
      symmetricLaws.glue (boundaryOps.twist A)
      (bordisms.ket partitionFunction (bordisms.dag f)) (symmetricLaws.ketBoundaryIsos.postUnitary
        partitionFunction X (boundaryOps.twist A) x)
    rw [symmetricLaws.ketBoundaryIsos.postUnitary_ket, bordisms.dagger_ket, bordisms.dagger_ket, bordisms.invol,
      symmetricLaws.ketBoundaryIsos.postUnitary_involutive partitionFunction (boundaryOps.twist A)
        (symmetricLaws.swaps.invol A X) x] at hs
    rw [symmetricLaws.ketBoundaryIsos.postUnitary_compose partitionFunction symmetricLaws.glue traceFolds,
      symmetricLaws.ketBoundaryIsos.postUnitary_ket,
      mixedTwist_ket symmetricLaws partitionFunction traceFolds]
    exact hs

end Wormholes.TracePairingData.CBU
