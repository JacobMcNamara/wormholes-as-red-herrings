module

public import Wormholes.CyclicIso
public import Wormholes.PathRotation

/-!
# Cyclic redundancy of associativity

On a triple of simple objects the change from one left-associated
column to the next has a sign. Three such signs have product one.
Cancelling them against the geometric cyclic identity leaves the third
associativity equation when the other two already hold.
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

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
  (tensorators : symmetricLaws.TensoratorMatrices sectors) (ht : tensorators ∈ symmetricLaws.linearSolutions
    sectors unitorLaws twistLaws)

include ht

theorem associates_iff_rotation (i j k : sectors.Index) :
    symmetricLaws.Associates sectors tensorators i j k ↔
      ∀ a b c m z, symmetricLaws.pathL sectors tensorators i j k a b c m z ≫
        symmetricLaws.cyclicSector sectors i j k =
        (symmetricLaws.exchangeSign sectors twistLaws i j * symmetricLaws.exchangeSign sectors twistLaws i
          k) • symmetricLaws.pathL sectors tensorators j k i b c a m z := by
  constructor
  · intro h a b c m z
    rw [cyclicSector, ← Category.assoc, h, symmetricLaws.pathR_swap sectors tensorators unitorLaws twistLaws ht]
  · intro h a b c m z
    apply (cancel_mono (symmetricLaws.swapIso (repHSProjector cylinders sectors i)
      (symmetricLaws.pairHSProjector sectors j k)).hom).mp
    rw [Category.assoc, symmetricLaws.pathR_swap sectors tensorators unitorLaws twistLaws ht]
    exact h a b c m z

theorem associates_cycle (hc : boundaryOps.CyclicLaw) (i j k : sectors.Index)
    (h₁ : symmetricLaws.Associates sectors tensorators i j k) (h₂ : symmetricLaws.Associates sectors
      tensorators j k i) :
    symmetricLaws.Associates sectors tensorators k i j := by
  rw [symmetricLaws.associates_iff_rotation sectors unitorLaws twistLaws tensorators ht] at h₁ h₂ ⊢
  intro c a b m z
  have he := congrArg (fun f => symmetricLaws.pathL sectors tensorators i j k a b c m z ≫ f)
    (symmetricLaws.cyclicSector_three sectors hc i j k)
  rw [Category.comp_id, ← Category.assoc, h₁, Linear.smul_comp, ← Category.assoc,
    h₂, Linear.smul_comp, smul_smul] at he
  have hs := symmetricLaws.exchangeSign_cycle sectors twistLaws i j k
  rw [← mul_assoc, mul_comm _ (symmetricLaws.exchangeSign sectors twistLaws k i * symmetricLaws.exchangeSign
    sectors twistLaws k j)] at hs
  rw [← he, smul_smul, hs, one_smul]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
