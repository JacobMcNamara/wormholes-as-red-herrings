module

public import Wormholes.HilbertSchmidtRightContraction
public import Wormholes.ProjectorImageDual
public import Wormholes.PreparationNorm

/-!
# Right insertion for represented projections

The right gluing identity specializes to a witness and its dual. The
adjoint square of the insertion is the squared Hilbert norm of the witness
times the dual projection representative.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}

namespace BoundaryOps.SymmetricLaws

variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector)

/-- The right insertion determined by a projection witness and its dual. -/
def rightInsertion :
    bordisms.HSHom partitionFunction (kets.bar X.obj) (disjointUnion.obj (kets.bar X.obj)
      (disjointUnion.obj X.obj (kets.bar X.obj))) :=
  symmetricLaws.ketBoundaryIsos.insertRightHS partitionFunction traceFolds X.obj x.ket
    (symmetricLaws.dualHSProjector x).ket (symmetricLaws.dualHSProjector x).ket

/-- Right contraction recovers the dual projection representative. -/
theorem right_contraction :
    compose partitionFunction traceFolds (kets.bar X.obj) (disjointUnion.obj (kets.bar X.obj)
      (disjointUnion.obj X.obj (kets.bar X.obj)))
      (kets.bar X.obj) (bordisms.dagger partitionFunction (symmetricLaws.rightInsertion x))
      (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (kets.bar X.obj)
        (boundaryOps.exchangeOuterRight X.obj (kets.bar X.obj))
        (symmetricLaws.rightInsertion x)) = (symmetricLaws.dualHSProjector x).ket := by
  simp only [rightInsertion, dualHSProjector_ket]
  rw [symmetricLaws.ketBoundaryIsos.contractRightHS partitionFunction traceFolds symmetricLaws.glue X.obj,
    x.self cylinders, x.idem cylinders, x.self cylinders,
    symmetricLaws.dual_idem x, symmetricLaws.dual_self x, symmetricLaws.dual_idem x, symmetricLaws.dual_idem x]

/-- The adjoint square of right insertion is its witness norm squared times
the dual projection. -/
theorem rightInsertion_dagger_self (unitorLaws : boundaryOps.UnitorLaws) (x : X.HSProjector) :
    compose partitionFunction traceFolds (kets.bar X.obj) (disjointUnion.obj (kets.bar X.obj)
      (disjointUnion.obj X.obj (kets.bar X.obj)))
      (kets.bar X.obj) (bordisms.dagger partitionFunction (symmetricLaws.rightInsertion x))
        (symmetricLaws.rightInsertion x) =
        ((‖x.ket‖ ^ 2 : ℝ) : ℂ) • (symmetricLaws.dualHSProjector x).ket := by
  let v := symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj x.ket
  let p := kets.ketHomUnitary partitionFunction X.obj X.obj x.ket
  let c := symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (kets.bar X.obj)
    (boundaryOps.unitR (kets.bar X.obj)) v
  let t := disjointUnion.tensor partitionFunction (kets.bar X.obj) (kets.bar X.obj) spatial.empty
    (disjointUnion.obj X.obj (kets.bar X.obj)) v p
  have hvself : bordisms.dagger partitionFunction v = v := symmetricLaws.dual_self x
  have hvidem : compose partitionFunction traceFolds _ _ _ v v = v := symmetricLaws.dual_idem x
  have hpinner : inner ℂ p p = ((‖x.ket‖ ^ 2 : ℝ) : ℂ) := by
    simp only [p, inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map, Complex.ofReal_pow]
    rfl
  have ht : compose partitionFunction traceFolds _ _ _ (bordisms.dagger partitionFunction t) t =
      ((‖x.ket‖ ^ 2 : ℝ) : ℂ) • disjointUnion.tensor partitionFunction _ _ _ _ v (spatial.emptyKet
        partitionFunction) := by
    dsimp only [t]
    rw [disjointUnion.tensor_dagger, ← disjointUnion.tensor_interchange partitionFunction traceFolds, hvself,
      hvidem,
      spatial.dagger_compose_preparation partitionFunction traceFolds, hpinner, map_smul]
  have hunit : compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _ v
    (spatial.emptyKet partitionFunction)) c = c := by
    dsimp only [c]
    rw [← symmetricLaws.ketBoundaryIsos.unitR_compose partitionFunction traceFolds unitorLaws, hvidem]
  have hc : compose partitionFunction traceFolds _ _ _ (bordisms.dagger partitionFunction c) c = v := by
    calc
      compose partitionFunction traceFolds _ _ _ (bordisms.dagger partitionFunction c) c =
          compose partitionFunction traceFolds _ _ _ (bordisms.dagger partitionFunction v) v := by
        dsimp only [c]
        apply ext_inner_left ℂ
        intro z
        rw [← compose_adjoint, ContinuousLinearMap.adjoint_inner_right,
          ← compose_adjoint, ContinuousLinearMap.adjoint_inner_right,
          ← symmetricLaws.ketBoundaryIsos.postUnitary_compose partitionFunction symmetricLaws.glue traceFolds]
        exact (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (kets.bar X.obj)
          (boundaryOps.unitR (kets.bar X.obj))).inner_map_map _ _
      _ = v := by rw [hvself, hvidem]
  change compose partitionFunction traceFolds _ _ _ (bordisms.dagger partitionFunction
    (compose partitionFunction traceFolds _ _ _ t c))
    (compose partitionFunction traceFolds _ _ _ t c) = ((‖x.ket‖ ^ 2 : ℝ) : ℂ) • v
  rw [dagger_compose, compose_assoc, ← compose_assoc partitionFunction traceFolds (bordisms.dagger
    partitionFunction t) t c,
    ht, map_smul, smul_apply, map_smul, hunit, hc]

end BoundaryOps.SymmetricLaws

end Wormholes.TracePairingData
