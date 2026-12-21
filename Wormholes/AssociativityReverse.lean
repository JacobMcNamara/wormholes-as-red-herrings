module

public import Wormholes.InnerSwap
public import Wormholes.PathSwapLeft
public import Wormholes.ReverseTriple

/-!
# Associativity is preserved by reversing the three inputs

Either path for reversal exchanges each unordered pair once. Even for
odd inputs their scalar factors agree and have square one.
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

include ht in
set_option maxHeartbeats 800000 in
theorem associates_reverse (h : boundaryOps.ReversalLaw) (i j k : sectors.Index)
    (ha : symmetricLaws.Associates sectors tensorators i j k) : symmetricLaws.Associates sectors tensorators
      k j i := by
  intro c b a m z
  have he := congrArg (fun f => symmetricLaws.pathL sectors tensorators i j k a b c m z ≫ f)
    (symmetricLaws.reverse_triple sectors h i j k)
  rw [← Category.assoc, ha, ← Category.assoc, symmetricLaws.pathR_swap_inner sectors tensorators unitorLaws
    twistLaws ht,
      Linear.smul_comp, ← Category.assoc, symmetricLaws.pathR_swap sectors tensorators unitorLaws twistLaws ht,
        Linear.smul_comp,
      ← Category.assoc, symmetricLaws.pathL_swap_inner sectors tensorators unitorLaws twistLaws ht,
        Linear.smul_comp,
      symmetricLaws.pathL_swap sectors tensorators unitorLaws twistLaws ht, smul_smul, smul_smul] at he
  have hs : symmetricLaws.exchangeSign sectors twistLaws i j * (symmetricLaws.exchangeSign sectors twistLaws
    k j * symmetricLaws.exchangeSign sectors twistLaws k i) =
      symmetricLaws.exchangeSign sectors twistLaws j k * (symmetricLaws.exchangeSign sectors twistLaws i k
        * symmetricLaws.exchangeSign sectors twistLaws i j) := by
    rw [symmetricLaws.exchangeSign_comm sectors twistLaws k j, symmetricLaws.exchangeSign_comm sectors
      twistLaws k i]
    ring
  rw [hs] at he
  have e2 : (symmetricLaws.exchangeSign sectors twistLaws j k * (symmetricLaws.exchangeSign sectors twistLaws
    i k * symmetricLaws.exchangeSign sectors twistLaws i j)) ^ 2 =
      1 := by
    rw [mul_pow, mul_pow, symmetricLaws.exchangeSign_sq, symmetricLaws.exchangeSign_sq,
      symmetricLaws.exchangeSign_sq,
      one_mul, one_mul]
  have he' := congrArg (fun v =>
    (symmetricLaws.exchangeSign sectors twistLaws j k * (symmetricLaws.exchangeSign sectors twistLaws i k *
      symmetricLaws.exchangeSign sectors twistLaws i j)) • v) he
  simpa only [smul_smul, ← pow_two, e2, one_smul] using he'

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
