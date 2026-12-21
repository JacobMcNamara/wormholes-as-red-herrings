module

public import Wormholes.TensorTransfer

/-!
# Tail actions on represented tensor powers

The ket of a restricted permutation is its boundary action on the power
witness. A permutation fixing the first factor therefore acts as the
identity on that factor tensored with the shorter power action.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (i : sectors.Index) (n : ℕ)

/-- The regular representative of a restricted power permutation is its
boundary action on the tensor-power witness. -/
theorem powerAction_ket (σ : Equiv.Perm (Fin n)) :
    (symmetricLaws.powerHSProjector sectors i n).outKet (symmetricLaws.powerAction sectors i n σ).hom =
      (symmetricLaws.perms (sectors.rep i).obj).act symmetricLaws.ketBoundaryIsos partitionFunction n σ
        (symmetricLaws.powerHSProjector sectors i n).ket :=
  symmetricLaws.outKet_post (Y := symmetricLaws.powerObj sectors i n)
    (symmetricLaws.powerHSProjector sectors i n)
    ((symmetricLaws.perms (sectors.rep i).obj).reorder n σ) (symmetricLaws.powerAction sectors i n σ).hom
    (symmetricLaws.powerAction_hom_val sectors i n σ)

/-- Tensoring with the first identity gives the pure tensor of the simple
witness and the representative of the remaining arrow. -/
theorem powerTensor_ket (f : symmetricLaws.powerObj sectors i n ⟶ symmetricLaws.powerObj sectors i n) :
    (symmetricLaws.powerHSProjector sectors i (n+1)).outKet (symmetricLaws.tensorMap (𝟙 (sectors.rep i)) f) =
      disjointUnion.tensor partitionFunction _ _ _ _ ((sectors.rep i).hsProjector cylinders (sectors.minimal
        i)).ket
        ((symmetricLaws.powerHSProjector sectors i n).outKet f) := by
  change (symmetricLaws.prodHSProjector ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
    (symmetricLaws.powerHSProjector sectors i n)).outKet
    (symmetricLaws.tensorMap (𝟙 (sectors.rep i)) f) = _
  rw [symmetricLaws.outKet_tensor, ((sectors.rep i).hsProjector cylinders (sectors.minimal i)).outKet_id
    cylinders]

/-- Fixing the first tensor factor restricts to the identity tensored with
the permutation action on the tail. -/
theorem powerAction_tail (σ : Equiv.Perm (Fin n)) :
    (symmetricLaws.powerAction sectors i (n+1) (permTail σ)).hom =
      symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.powerAction sectors i n σ).hom := by
  apply (symmetricLaws.powerHSProjector sectors i (n+1)).outKet_injective
  have hk := symmetricLaws.powerTensor_ket sectors i n (symmetricLaws.powerAction sectors i n σ).hom
  have ht := congrArg
    (disjointUnion.tensor partitionFunction _ _ _ _ ((sectors.rep i).hsProjector cylinders (sectors.minimal
      i)).ket)
    (symmetricLaws.powerAction_ket sectors i n σ)
  exact (symmetricLaws.powerAction_ket sectors i (n+1) (permTail σ)).trans
    (((symmetricLaws.perms (sectors.rep i).obj).act_tail symmetricLaws.ketBoundaryIsos partitionFunction
      symmetricLaws.posts
      ((sectors.rep i).hsProjector cylinders (sectors.minimal i)).ket n σ).trans (hk.trans ht).symm)

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
