module

public import Wormholes.HilbertSchmidtLeftContraction
public import Wormholes.ProjectorImageDual
public import Wormholes.PreparationNorm

/-!
# Left insertion and contraction for represented projections

The completed left contraction collapses to the witness of a projection.
The dagger product of the insertion itself is the squared norm of the
witness times that same witness.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets}

namespace BoundaryOps.KetBoundaryIsos

variable (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction : PartitionFunction reflection)
  (traceFolds : bordisms.TraceFolds)

/-- A common relabeling of the outgoing boundary cancels in a dagger product. -/
theorem postUnitary_dagger_compose (gluing : boundaryOps.Gluing) {A B C E : Obj}
    (u : boundaryOps.Iso B C) (f : bordisms.HSHom partitionFunction A B)
      (g : bordisms.HSHom partitionFunction E B) :
    compose partitionFunction traceFolds E C A (bordisms.dagger partitionFunction (ketBoundaryIsos.postUnitary
      partitionFunction A u f))
      (ketBoundaryIsos.postUnitary partitionFunction E u g) = compose partitionFunction traceFolds E B A
        (bordisms.dagger partitionFunction f) g := by
  apply ext_inner_left ℂ
  intro v
  rw [← compose_adjoint partitionFunction traceFolds E (ketBoundaryIsos.postUnitary partitionFunction A u f),
    ContinuousLinearMap.adjoint_inner_right, ← ketBoundaryIsos.postUnitary_compose partitionFunction gluing
      traceFolds u f v,
    LinearIsometryEquiv.inner_map_map, ← compose_adjoint partitionFunction traceFolds E f,
    ContinuousLinearMap.adjoint_inner_right]

end BoundaryOps.KetBoundaryIsos

namespace BoundaryOps.SymmetricLaws

variable (symmetricLaws : boundaryOps.SymmetricLaws) {X : ProjectorImage bordisms partitionFunction traceFolds}
  (x : X.HSProjector)

/-- The left insertion of the completed witness of a projection. -/
def leftInsertion : bordisms.HSHom partitionFunction X.obj (disjointUnion.obj (disjointUnion.obj X.obj
    (kets.bar X.obj)) X.obj) :=
  symmetricLaws.ketBoundaryIsos.insertLeftHS partitionFunction traceFolds X.obj x.ket x.ket x.ket

/-- Reversing the inserted strand and contracting recovers the projection witness. -/
theorem left_contraction :
    compose partitionFunction traceFolds X.obj (disjointUnion.obj (disjointUnion.obj X.obj (kets.bar X.obj))
      X.obj) X.obj
      (bordisms.dagger partitionFunction (symmetricLaws.leftInsertion x))
      (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X.obj (boundaryOps.exchangeOuterLeft X.obj
        (kets.bar X.obj))
        (symmetricLaws.leftInsertion x)) = x.ket := by
  simpa only [leftInsertion, x.self cylinders, x.idem cylinders] using
    symmetricLaws.ketBoundaryIsos.contractLeftHS partitionFunction traceFolds symmetricLaws.glue X.obj x.ket
      x.ket x.ket x.ket x.ket x.ket

/-- The dagger product of a left insertion is its witness's squared norm
times the original projection witness. -/
theorem leftInsertion_dagger_compose (unitorLaws : boundaryOps.UnitorLaws) :
    compose partitionFunction traceFolds X.obj (disjointUnion.obj (disjointUnion.obj X.obj (kets.bar X.obj))
      X.obj) X.obj
      (bordisms.dagger partitionFunction (symmetricLaws.leftInsertion x)) (symmetricLaws.leftInsertion x) =
      ((‖x.ket‖ ^ 2 : ℝ) : ℂ) • x.ket := by
  let w := kets.ketHomUnitary partitionFunction X.obj X.obj x.ket
  let b := symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X.obj (boundaryOps.unitL X.obj) x.ket
  let t := disjointUnion.tensor partitionFunction spatial.empty (disjointUnion.obj X.obj (kets.bar X.obj))
    X.obj X.obj w x.ket
  have htt : compose partitionFunction traceFolds (disjointUnion.obj spatial.empty X.obj)
      (disjointUnion.obj (disjointUnion.obj X.obj (kets.bar X.obj)) X.obj)
        (disjointUnion.obj spatial.empty X.obj)
      (bordisms.dagger partitionFunction t) t = ((‖x.ket‖ ^ 2 : ℝ) : ℂ) •
        disjointUnion.tensor partitionFunction spatial.empty spatial.empty X.obj X.obj (spatial.emptyKet
          partitionFunction) x.ket := by
    dsimp only [t]
    rw [disjointUnion.tensor_dagger, ← disjointUnion.tensor_interchange, x.self cylinders, x.idem cylinders,
      spatial.dagger_compose_preparation, inner_self_eq_norm_sq_to_K]
    dsimp only [w]
    rw [LinearIsometryEquiv.norm_map, map_smul]
    simp only [smul_apply, Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]
  have hv : compose partitionFunction traceFolds X.obj (disjointUnion.obj spatial.empty X.obj)
    (disjointUnion.obj spatial.empty X.obj)
      (disjointUnion.tensor partitionFunction spatial.empty spatial.empty X.obj X.obj (spatial.emptyKet
        partitionFunction) x.ket) b = b := by
    have hh := symmetricLaws.ketBoundaryIsos.unitL_compose partitionFunction traceFolds unitorLaws x.ket x.ket
    rw [x.idem cylinders] at hh
    exact hh.symm
  have hb : compose partitionFunction traceFolds X.obj (disjointUnion.obj spatial.empty X.obj) X.obj
    (bordisms.dagger partitionFunction b) b = x.ket := by
    dsimp only [b]
    rw [symmetricLaws.ketBoundaryIsos.postUnitary_dagger_compose partitionFunction traceFolds
      symmetricLaws.glue, x.self cylinders, x.idem cylinders]
  change compose partitionFunction traceFolds _ _ _ (bordisms.dagger partitionFunction
    (compose partitionFunction traceFolds _ _ _ t b))
    (compose partitionFunction traceFolds _ _ _ t b) = _
  rw [dagger_compose, compose_assoc, ← compose_assoc partitionFunction traceFolds (bordisms.dagger
    partitionFunction t) t b, htt]
  simp only [map_smul, smul_apply]
  rw [hv, hb]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
