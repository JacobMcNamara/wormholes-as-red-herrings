module

public import Wormholes.MorphismOrbit
public import Wormholes.PowerTail
public import Wormholes.GramWeights

/-!
# A contraction test with a supported operator on the tail

The permutation of a projected tensor power is tested against the
identity tensored with any supported operator. A fixed first position
contributes the dimension. Every other insertion contributes the parity.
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


variable (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index) (n : ℕ)

theorem power_tensor_test (j : Fin (n+1)) (σ : Equiv.Perm (Fin n))
    (f : symmetricLaws.powerObj sectors i n ⟶ symmetricLaws.powerObj sectors i n) :
    inner ℂ ((symmetricLaws.powerHSProjector sectors i (n+1)).outKet (symmetricLaws.tensorMap (𝟙
      (sectors.rep i)) f))
      ((symmetricLaws.powerHSProjector sectors i (n+1)).outKet
        (symmetricLaws.powerAction sectors i (n+1) (Equiv.Perm.decomposeFin.symm (j,σ))).hom) =
      (if j = 0 then (sectors.d cylinders i : ℂ) else symmetricLaws.sign twistLaws sectors i) *
        inner ℂ ((symmetricLaws.powerHSProjector sectors i n).outKet f)
          ((symmetricLaws.powerHSProjector sectors i n).outKet (symmetricLaws.powerAction sectors i n
            σ).hom) := by
  erw [symmetricLaws.powerTensor_ket sectors i n f, symmetricLaws.powerAction_ket sectors i (n+1),
    symmetricLaws.powerAction_ket sectors i n,
    ← sectors.repHSProjector_inner cylinders (symmetricLaws.integralSectorDimensions sectors) i]
  let x := (sectors.rep i).hsProjector cylinders (sectors.minimal i)
  have ht := symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar_apply partitionFunction symmetricLaws.glue
    traceFolds symmetricLaws.swaps.invol twistLaws.natural
    (sectors.rep i) (sectors.minimal i) x.ket x.eq
  exact (symmetricLaws.perms (sectors.rep i).obj).tensor_inner_permutation partitionFunction traceFolds
    symmetricLaws.posts symmetricLaws.coherent
    symmetricLaws.trace symmetricLaws.swaps symmetricLaws.dualityAndSymmetry (sectors.minimal i).1 x.ket x.eq
      (symmetricLaws.sign twistLaws sectors i) ht n j σ
      ((symmetricLaws.powerHSProjector sectors i n).outKet f)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
