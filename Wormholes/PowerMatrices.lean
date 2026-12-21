module

public import Wormholes.PowerAction
public import Wormholes.SectorDecompositionMatrices

/-!
# Finite matrices of the geometric permutation action

No realization is chosen. Each tensor power of the image of a minimal projector
has a finite resolution and its matrices carry the action.
The trace is the regular coefficient of the permuted tensor power.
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

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (i : sectors.Index) (n : ℕ)

abbrev powerDecomposition := (symmetricLaws.powerResolution sectors i n).decomposition

abbrev PowerIx := (symmetricLaws.powerDecomposition sectors i n).Ix cylinders

def powerMatrix (σ : Equiv.Perm (Fin n)) : Matrix (symmetricLaws.PowerIx sectors i n)
    (symmetricLaws.PowerIx sectors i n) ℂ :=
  (symmetricLaws.powerDecomposition sectors i n).operator cylinders (symmetricLaws.powerDecomposition sectors
    i n) (symmetricLaws.powerAction sectors i n σ).hom

theorem powerMatrix_one : symmetricLaws.powerMatrix sectors i n 1 = 1 := by
  unfold powerMatrix
  rw [symmetricLaws.powerAction_id, SectorRepresentatives.SectorDecomposition.operator_id]

theorem powerMatrix_mul (σ τ : Equiv.Perm (Fin n)) :
    symmetricLaws.powerMatrix sectors i n (σ * τ) = symmetricLaws.powerMatrix sectors i n σ *
      symmetricLaws.powerMatrix sectors i n τ := by
  unfold powerMatrix
  rw [symmetricLaws.powerAction_mul, SectorRepresentatives.SectorDecomposition.operator_comp _ cylinders
    (symmetricLaws.powerDecomposition sectors i n)]

theorem powerMatrix_adjoint (σ : Equiv.Perm (Fin n)) :
    (symmetricLaws.powerMatrix sectors i n σ).conjTranspose = symmetricLaws.powerMatrix sectors i n σ⁻¹ := by
  unfold powerMatrix
  rw [← SectorRepresentatives.SectorDecomposition.operator_dagger, symmetricLaws.powerAction_adjoint]

theorem powerMatrix_trace (σ : Equiv.Perm (Fin n))
    (a : bordisms.HSHom partitionFunction (sectors.rep i).obj (sectors.rep i).obj)
    (ha : regularL partitionFunction traceFolds a = (sectors.rep i).projector) :
    (symmetricLaws.powerMatrix sectors i n σ).trace =
      inner ℂ (disjointUnion.tensorPower spatial a n)
        ((symmetricLaws.perms (sectors.rep i).obj).act symmetricLaws.ketBoundaryIsos partitionFunction n σ
          (disjointUnion.tensorPower spatial a n)) := by
  let X := symmetricLaws.powerObj sectors i n
  let v := disjointUnion.tensorPower spatial a n
  have hv : regularL partitionFunction traceFolds v = X.projector := symmetricLaws.powerRegular sectors i n a ha
  have hfix : X.projector X.obj v = v :=
    regularL_injective partitionFunction traceFolds cylinders
      ((projector_subvector partitionFunction traceFolds X.isProjector X.isProjector.under_self
        X.isProjector hv).trans hv.symm)
  refine ((symmetricLaws.powerResolution sectors i n).trace_operator cylinders
    (symmetricLaws.integralSectorDimensions sectors)
    (symmetricLaws.powerAction sectors i n σ).hom v hv).symm.trans ?_
  change inner ℂ v ((symmetricLaws.perms (sectors.rep i).obj).act symmetricLaws.ketBoundaryIsos
    partitionFunction n σ (X.projector X.obj v)) = _
  rw [hfix]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
