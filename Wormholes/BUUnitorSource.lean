module

public import Wormholes.KetNaturality

/-!
# The left unitor at the incoming boundary

For f ∈ ⟨⟨∅ ⊔ X | Y⟩⟩ take f†, identify ∅ ⊔ X with X at its outgoing
boundary, and take the dagger again. Naturality of the left unitor
then gives the composition formula on the whole Hilbert space.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {X Y V : Obj}

theorem dagger_emptyKet (spatial : bordisms.SpatialData) (partitionFunction : PartitionFunction reflection) :
    bordisms.dagger partitionFunction (spatial.emptyKet partitionFunction) =
      spatial.emptyKet partitionFunction := by
  have h := congrArg bordisms.dag (spatial.unit_in (bordisms.dag (spatial.closed.symm 1)))
  rw [bordisms.reverse, bordisms.invol, spatial.unit_in] at h
  rw [SpatialData.emptyKet, bordisms.dagger_ket, h]

/-- The unitary ⟨⟨∅ ⊔ X | Y⟩⟩ ≅ ⟨⟨X | Y⟩⟩ induced by the left unitor. -/
def removeUnitSource (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
    PartitionFunction reflection) (X Y : Obj) :
    bordisms.HSHom partitionFunction (disjointUnion.obj spatial.empty X) Y ≃ₗᵢ[ℂ] bordisms.HSHom
      partitionFunction X Y :=
  ((bordisms.dagger partitionFunction).trans (ketBoundaryIsos.postUnitary partitionFunction Y
    (boundaryOps.unitL X)).symm).trans (bordisms.dagger partitionFunction)

theorem removeUnitSource_post_dagger (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
    PartitionFunction reflection)
    (b : bordisms.HSHom partitionFunction (disjointUnion.obj spatial.empty X) Y) :
    ketBoundaryIsos.postUnitary partitionFunction Y (boundaryOps.unitL X) (bordisms.dagger partitionFunction
      (removeUnitSource ketBoundaryIsos partitionFunction X Y b)) = bordisms.dagger partitionFunction b := by
  change ketBoundaryIsos.postUnitary partitionFunction Y (boundaryOps.unitL X)
    (bordisms.dagger partitionFunction (bordisms.dagger partitionFunction ((ketBoundaryIsos.postUnitary
      partitionFunction Y (boundaryOps.unitL X)).symm (bordisms.dagger partitionFunction b)))) = _
  rw [bordisms.dagger_invol, LinearIsometryEquiv.apply_symm_apply]

theorem removeUnitSource_ket (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
    PartitionFunction reflection)
    (b : bordisms.Hom (disjointUnion.obj spatial.empty X) Y) :
    removeUnitSource ketBoundaryIsos partitionFunction X Y (bordisms.ket partitionFunction b) =
      bordisms.ket partitionFunction (bordisms.dag ((ketBoundaryIsos.postEquiv (boundaryOps.unitL X)).symm
        (bordisms.dag b))) := by
  apply (bordisms.dagger partitionFunction).injective
  apply (ketBoundaryIsos.postUnitary partitionFunction Y (boundaryOps.unitL X)).injective
  rw [removeUnitSource_post_dagger, bordisms.dagger_ket, bordisms.dagger_ket, bordisms.invol,
    ketBoundaryIsos.postUnitary_ket]
  exact congrArg (bordisms.ket partitionFunction) ((ketBoundaryIsos.postEquiv (boundaryOps.unitL
    X)).apply_symm_apply (bordisms.dag b)).symm

/-- The empty component disappears from a tensor action on the source,
while the multiplier at the other boundary is unchanged. -/
theorem removeUnitSource_comp (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (gluing : boundaryOps.Gluing)
    (unitorLaws : boundaryOps.UnitorLaws)
    (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
      (f : bordisms.HSHom partitionFunction Y V)
    (b : bordisms.HSHom partitionFunction (disjointUnion.obj spatial.empty X) Y)
      (g : bordisms.HSHom partitionFunction X X) :
    removeUnitSource ketBoundaryIsos partitionFunction X V
        (compose partitionFunction traceFolds _ _ _ (compose partitionFunction traceFolds _ _ _ f b)
          (disjointUnion.tensor partitionFunction _ _ _ _ (spatial.emptyKet partitionFunction) g)) =
      compose partitionFunction traceFolds _ _ _ (compose partitionFunction traceFolds _ _ _ f
        (removeUnitSource ketBoundaryIsos partitionFunction X Y b)) g := by
  apply (bordisms.dagger partitionFunction).injective
  apply (ketBoundaryIsos.postUnitary partitionFunction V (boundaryOps.unitL X)).injective
  rw [removeUnitSource_post_dagger, dagger_compose, dagger_compose, disjointUnion.tensor_dagger,
    dagger_emptyKet, dagger_compose, dagger_compose, ketBoundaryIsos.unitL_compose partitionFunction traceFolds
      unitorLaws,
    ketBoundaryIsos.postUnitary_compose partitionFunction gluing traceFolds, removeUnitSource_post_dagger]

end Wormholes.TracePairingData.CBU
