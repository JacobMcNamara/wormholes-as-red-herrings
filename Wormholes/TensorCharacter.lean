module

public import Wormholes.TracedAction
public import Wormholes.MixedKernel

/-!
# Characters of products on the geometric side

The action on a product projection uses the tensor of the supported
arrows, before taking any matrix coordinates. The trace comes from
factorization of the regular Hilbert inner product. Hence the positive
kernel can use any resolution of the actual product projection.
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


variable {J K E V : Type*} [Group J] [Group K] [Fintype E] [Fintype V]
  {X Y : ProjectorImage bordisms partitionFunction traceFolds} {M : MatrixAction J E} {N : MatrixAction K V}
  (a : X.TracedAction M) (b : Y.TracedAction N)

def tensorTraced : (symmetricLaws.prod X Y).TracedAction (M.tensor N) where
  hsProjector := symmetricLaws.prodHSProjector a.hsProjector b.hsProjector
  act g := symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing (a.act g.1) (b.act g.2)
  one := by rw [Prod.fst_one, Prod.snd_one, a.one, b.one]; rfl
  mul g h := by
    rw [Prod.fst_mul, Prod.snd_mul, a.mul, b.mul, TensorData.PartialComposition.tensorHom_comp]
  dagger g := by
    rw [TensorData.PartialComposition.dagger_tensorHom, a.dagger, b.dagger]
    rfl
  trace g := by
    rw [MatrixAction.trace_tensor, a.trace, b.trace]
    change _ = inner ℂ (disjointUnion.tensor partitionFunction _ _ _ _ a.hsProjector.ket b.hsProjector.ket)
      (symmetricLaws.ketBoundaryIsos.partialComposition.product partitionFunction (a.act g.1).val
        (b.act g.2).val (disjointUnion.obj X.obj Y.obj)
        (disjointUnion.tensor partitionFunction _ _ _ _ a.hsProjector.ket b.hsProjector.ket))
    rw [symmetricLaws.ketBoundaryIsos.partialComposition.product_tensor partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing
      (a.act g.1).property.1 (b.act g.2).property.1, disjointUnion.tensor_inner]

theorem tensorCharacter (resolution : sectors.Resolution (symmetricLaws.prod X Y)) :
    CommonCharacter (M.tensor N).mat ((symmetricLaws.tensorTraced a b).matrix cylinders resolution) :=
  (symmetricLaws.tensorTraced a b).character cylinders resolution (symmetricLaws.integralSectorDimensions
    sectors)

open Matrix

theorem tensorTransfer_gram (resolution : sectors.Resolution (symmetricLaws.prod X Y))
    {L B : Type*} [Fintype L] [Fintype B]
    (A : L → Matrix (resolution.decomposition.Ix cylinders) B ℂ) (v : L → E × V → ℂ) :
    (Matrix.of (fun i j =>
      (star (v i) ⬝ᵥ ((symmetricLaws.tensorCharacter sectors a b resolution).transfer
        (A i * (A j)ᴴ)).mulVec (v j)).re)).PosSemidef :=
  (symmetricLaws.tensorCharacter sectors a b resolution).transfer_gram A v

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
