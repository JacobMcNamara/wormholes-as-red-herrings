module

public import Wormholes.OutputFlip
public import Wormholes.InvolutionConjugacy

/-!
# Solving the exchange equations

After accounting for all vector coordinates, the two transpositions
are unitary involutions of the same trace in equal finite dimension.
They are conjugate. Transport handles all pairs of distinct labels.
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

variable (twistLaws : boundaryOps.TwistLaws)
  (inv : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))

def Exchanges (V : ∀ i j, symmetricLaws.Tensorator sectors i j) : Prop :=
  ∀ i j x, symmetricLaws.outputFlip sectors i j (V i j x) = V j i (symmetricLaws.inputFlip sectors twistLaws
    i j x)

include inv in
theorem diagonal_exchange (i : sectors.Index) :
    ∃ T : symmetricLaws.Tensorator sectors i i, ∀ x, symmetricLaws.outputFlip sectors i i (T x) =
      T (symmetricLaws.inputFlip sectors twistLaws i i x) := by
  refine unitary_involution_conjugacy (symmetricLaws.inputFlip sectors twistLaws i i)
    (symmetricLaws.outputFlip sectors i i)
    (symmetricLaws.inputFlip_inverse sectors twistLaws i i) (symmetricLaws.outputFlip_inverse sectors inv i i)
    (symmetricLaws.chooseTensorator sectors i i).toLinearEquiv.finrank_eq ?_
  exact (symmetricLaws.inputFlip_trace sectors twistLaws i).trans (symmetricLaws.outputFlip_trace sectors
    twistLaws i).symm

include inv in
theorem exists_exchanges : ∃ V, symmetricLaws.Exchanges sectors twistLaws V :=
  choose_exchange_unitaries (TensoratorDomain cylinders sectors) (symmetricLaws.TensoratorCodomain sectors)
    (symmetricLaws.inputFlip sectors twistLaws) (symmetricLaws.outputFlip sectors)
    (symmetricLaws.inputFlip_inverse sectors twistLaws) (symmetricLaws.outputFlip_inverse sectors inv)
    (symmetricLaws.chooseTensorator sectors) (symmetricLaws.diagonal_exchange sectors twistLaws inv)

theorem exchange_holds {V : ∀ i j, symmetricLaws.Tensorator sectors i j}
    (hV : symmetricLaws.Exchanges sectors twistLaws V)
    (i j : sectors.Index) (q : symmetricLaws.FusionBasisIndex sectors j i)
    (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors j i q))
      (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) :
    (symmetricLaws.swapEquation sectors twistLaws i j q z a b).Holds (symmetricLaws.family sectors V) := by
  rw [symmetricLaws.swapEquation_iff]
  simp only [symmetricLaws.eval_family]
  have he := hV i j (EuclideanSpace.single (a,b) 1)
  rw [symmetricLaws.inputFlip_single, map_smul] at he
  exact (symmetricLaws.outputFlip_apply sectors i j _ q z).symm.trans
    (congrArg (fun x : symmetricLaws.TensoratorCodomain sectors j i => x ⟨q,z⟩) he)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
