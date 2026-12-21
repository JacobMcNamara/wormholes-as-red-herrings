module

public import Wormholes.ActionTransfer
public import Wormholes.ActionSpan
public import Wormholes.TensoratorComponents

/-!
# The action transfer is canonical and factors for independent actions

The finite resolutions used to compute any of the three transfers
can be chosen independently. There is no tensorator assumption.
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


open Matrix
open scoped Kronecker

variable {X Y : ProjectorImage bordisms partitionFunction traceFolds}
  {B I C J : Type*} [Group B] [Group C] [Fintype I] [Fintype J]
  {M : MatrixAction B I} {N : MatrixAction C J}
  (a : X.TracedAction M) (b : Y.TracedAction N)
  (resolution₁ : sectors.Resolution X) (resolution₂ : sectors.Resolution Y)

theorem actionTransfer_mem (f : X ⟶ X) :
    symmetricLaws.actionTransfer sectors a resolution₁ f ∈ Submodule.span ℂ (Set.range M.mat) :=
  (a.character cylinders resolution₁ (symmetricLaws.integralSectorDimensions sectors)).transfer_mem_span
    (resolution₁.decomposition.operator cylinders resolution₁.decomposition f)

theorem actionTransfer_unique (f : X ⟶ X) (m : Matrix I I ℂ)
    (hm : m ∈ Submodule.span ℂ (Set.range M.mat))
    (ht : ∀ g, (m * M.mat g).trace =
      inner ℂ (a.hsProjector.outKet (a.act g⁻¹)) (a.hsProjector.outKet f)) :
    symmetricLaws.actionTransfer sectors a resolution₁ f = m := by
  refine (a.character cylinders resolution₁ (symmetricLaws.integralSectorDimensions
    sectors)).transfer_eq_of_span_trace
    (resolution₁.decomposition.operator cylinders resolution₁.decomposition f) m hm ?_
  intro g
  rw [ht, ← resolution₁.operator_pairing cylinders (symmetricLaws.integralSectorDimensions sectors)
    a.hsProjector a.hsProjector resolution₁.decomposition,
    ← resolution₁.decomposition.operator_dagger cylinders resolution₁.decomposition, a.dagger, inv_inv,
      Matrix.trace_mul_comm]
  rfl

theorem actionTransfer_independent (sectors' : SectorRepresentatives bordisms partitionFunction traceFolds)
    (T' : sectors'.Resolution X)
    (f : X ⟶ X) :
    symmetricLaws.actionTransfer sectors a resolution₁ f = symmetricLaws.actionTransfer sectors' a T' f :=
  symmetricLaws.actionTransfer_unique sectors a resolution₁ f _ (symmetricLaws.actionTransfer_mem sectors'
    a T' f)
    (symmetricLaws.actionTransfer_pairing sectors' a T' f)

theorem actionTransfer_tensor (resolution₃ : sectors.Resolution (symmetricLaws.prod X Y)) (f : X ⟶ X)
    (g : Y ⟶ Y) :
    symmetricLaws.actionTransfer sectors (symmetricLaws.tensorTraced a b) resolution₃ (symmetricLaws.tensorMap
      f g) =
      symmetricLaws.actionTransfer sectors a resolution₁ f ⊗ₖ symmetricLaws.actionTransfer sectors b
        resolution₂ g := by
  refine symmetricLaws.actionTransfer_unique sectors (symmetricLaws.tensorTraced a b) resolution₃ _ _
    (M.tensor_mem_span N (symmetricLaws.actionTransfer_mem sectors a resolution₁ f)
      (symmetricLaws.actionTransfer_mem sectors b resolution₂ g)) ?_
  rintro ⟨h,k⟩
  rw [MatrixAction.tensor_mat, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    symmetricLaws.actionTransfer_pairing sectors a resolution₁, symmetricLaws.actionTransfer_pairing sectors
      b resolution₂]
  change _ = inner ℂ
    ((symmetricLaws.prodHSProjector a.hsProjector b.hsProjector).outKet (symmetricLaws.tensorMap (a.act h⁻¹)
      (b.act k⁻¹)))
    ((symmetricLaws.prodHSProjector a.hsProjector b.hsProjector).outKet (symmetricLaws.tensorMap f g))
  unfold tensorMap
  rw [symmetricLaws.outKet_tensor a.hsProjector b.hsProjector, symmetricLaws.outKet_tensor a.hsProjector
    b.hsProjector]
  exact (disjointUnion.tensor_inner partitionFunction _ _ _ _).symm

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
