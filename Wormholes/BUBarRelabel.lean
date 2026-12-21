module

public import Wormholes.BUAuxiliaryConjugation
public import Wormholes.BUExchangeIntertwines

/-!
# Relabeling the auxiliary source after a double identification

Relabelings at opposite ends of a bordism commute on the completed
overlap. A positive collar separates the two ends on geometric kets.
Pulling the source of the double relabeling back thus leaves only the
chosen identification of the target.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {X Y A B : Obj}

theorem relabelSource_preUnitary (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
    PartitionFunction reflection)
    (e : boundaryOps.Iso X Y) (x : bordisms.HSHom partitionFunction X A) :
    relabelSource ketBoundaryIsos partitionFunction e A (preUnitary ketBoundaryIsos partitionFunction e A x) =
      x := by
  simp only [relabelSource, preUnitary, LinearIsometryEquiv.trans_apply, bordisms.dagger_invol,
    LinearIsometryEquiv.symm_apply_apply]

/-- Relabeling the source acts on the incoming factor of a product. -/
theorem preUnitary_compose (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (gluing : boundaryOps.Gluing)
    (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) (e : boundaryOps.Iso X Y) (g : bordisms.HSHom partitionFunction A B)
      (x : bordisms.HSHom partitionFunction X A) :
    preUnitary ketBoundaryIsos partitionFunction e B (compose partitionFunction traceFolds _ _ _ g x) =
      compose partitionFunction traceFolds _ _ _ g (preUnitary ketBoundaryIsos partitionFunction e A x) := by
  simp only [preUnitary, LinearIsometryEquiv.trans_apply, dagger_compose,
    ketBoundaryIsos.postUnitary_compose partitionFunction gluing traceFolds, bordisms.dagger_invol]

/-- Independent identifications of the two endpoints commute. -/
theorem preUnitary_postUnitary (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (gluing : boundaryOps.Gluing)
    (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) (e : boundaryOps.Iso X Y) (d : boundaryOps.Iso A B)
      (x : bordisms.HSHom partitionFunction X A) :
    ketBoundaryIsos.postUnitary partitionFunction Y d (preUnitary ketBoundaryIsos partitionFunction e A x) =
      preUnitary ketBoundaryIsos partitionFunction e B (ketBoundaryIsos.postUnitary partitionFunction X d
        x) := by
  induction x using (bordisms.homKernel partitionFunction X A).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul c x hx => simp only [map_smul, hx]
  | hket f =>
    change ketBoundaryIsos.postUnitary partitionFunction Y d (preUnitary ketBoundaryIsos partitionFunction e A
      (bordisms.ket partitionFunction f)) =
      preUnitary ketBoundaryIsos partitionFunction e B (ketBoundaryIsos.postUnitary partitionFunction X d
        (bordisms.ket partitionFunction f))
    obtain ⟨t, _, g, rfl⟩ := cylinders.cut f
    rw [← compose_ket partitionFunction traceFolds, preUnitary_compose ketBoundaryIsos gluing partitionFunction
      traceFolds, ketBoundaryIsos.postUnitary_compose partitionFunction gluing traceFolds,
      ketBoundaryIsos.postUnitary_compose partitionFunction gluing traceFolds,
        preUnitary_compose ketBoundaryIsos gluing partitionFunction traceFolds]

theorem relabelSource_doubleConjugationHS (symmetricLaws : boundaryOps.SymmetricLaws) (partitionFunction :
    PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) (x : bordisms.HSHom partitionFunction A B) :
    relabelSource symmetricLaws.ketBoundaryIsos partitionFunction (boundaryOps.double A)
      (kets.bar (kets.bar B)) (doubleConjugationHS symmetricLaws partitionFunction A B x) =
      symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.double B) x := by
  rw [doubleConjugationHS, LinearIsometryEquiv.trans_apply,
    preUnitary_postUnitary symmetricLaws.ketBoundaryIsos symmetricLaws.glue partitionFunction traceFolds,
      relabelSource_preUnitary]

end Wormholes.TracePairingData.CBU
