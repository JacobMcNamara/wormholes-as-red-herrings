module

public import Wormholes.PathExpansion
public import Wormholes.TensoratorComponentSymmetry
public import Wormholes.SwapUnit

/-!
# Rotating three inputs of a channel

Exchanging the first simple input with the pair of remaining inputs
rotates a right-associated path into a left-associated path. The sign is
independent of the intermediate occurrence, since each occurrence has
the parity of the pair. Three successive rotation signs multiply to one.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)

/-- Moving one simple input past a summand of a product gives the
product of its signs with the two factors. -/
theorem exchangeSign_fusion (twistLaws : boundaryOps.TwistLaws) (i j k : sectors.Index)
    (p : symmetricLaws.FusionBasisIndex sectors j k) :
    symmetricLaws.exchangeSign sectors twistLaws i (symmetricLaws.outputSector sectors j k p) =
      symmetricLaws.exchangeSign sectors twistLaws i j * symmetricLaws.exchangeSign sectors twistLaws i k := by
  have hf : symmetricLaws.sign twistLaws sectors (symmetricLaws.outputSector sectors j k p) =
    symmetricLaws.sign twistLaws sectors j * symmetricLaws.sign twistLaws sectors k :=
    symmetricLaws.sign_fusion twistLaws sectors j k (symmetricLaws.resolution sectors j k) p
  unfold exchangeSign
  rw [hf]
  rcases symmetricLaws.sign_cases twistLaws sectors i with hi | hi <;>
    rcases symmetricLaws.sign_cases twistLaws sectors j with hj | hj <;>
    rcases symmetricLaws.sign_cases twistLaws sectors k with hk | hk <;>
    norm_num [hi, hj, hk]

/-- During a full cycle each pair contributes its sign twice. -/
theorem exchangeSign_cycle (twistLaws : boundaryOps.TwistLaws) (i j k : sectors.Index) :
    (symmetricLaws.exchangeSign sectors twistLaws i j * symmetricLaws.exchangeSign sectors twistLaws i k) *
      ((symmetricLaws.exchangeSign sectors twistLaws j k * symmetricLaws.exchangeSign sectors twistLaws j i) *
        (symmetricLaws.exchangeSign sectors twistLaws k i * symmetricLaws.exchangeSign sectors twistLaws k
          j)) = 1 := by
  rw [symmetricLaws.exchangeSign_comm sectors twistLaws j i, symmetricLaws.exchangeSign_comm sectors twistLaws
    k i, symmetricLaws.exchangeSign_comm sectors twistLaws k j]
  calc
    _ = symmetricLaws.exchangeSign sectors twistLaws i j ^ 2 * symmetricLaws.exchangeSign sectors twistLaws
      i k ^ 2 *
        symmetricLaws.exchangeSign sectors twistLaws j k ^ 2 := by ring
    _ = 1 := by rw [symmetricLaws.exchangeSign_sq, symmetricLaws.exchangeSign_sq, symmetricLaws.exchangeSign_sq, one_mul, one_mul]

/-- The first input moves through the intermediate channel by naturality.
Only the outer channel is exchanged, so no associativity equation is used. -/
theorem pathR_swap (tensorators : symmetricLaws.TensoratorMatrices sectors) (unitorLaws :
    boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
    (ht : tensorators ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws) (i j k : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (c : FiberIndex cylinders sectors k)
    (m : sectors.Index) (z : FiberIndex cylinders sectors m) :
    symmetricLaws.pathR sectors tensorators i j k a b c m z ≫ (symmetricLaws.swapIso (repHSProjector cylinders
      sectors i) (symmetricLaws.pairHSProjector sectors j k)).hom =
      (symmetricLaws.exchangeSign sectors twistLaws i j * symmetricLaws.exchangeSign sectors twistLaws i k)
        • symmetricLaws.pathL sectors tensorators j k i b c a m z := by
  rw [symmetricLaws.pathR_expand, symmetricLaws.pathL_expand]
  simp only [Preadditive.sum_comp, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hn : symmetricLaws.tensorMap (𝟙 (sectors.rep i)) ((symmetricLaws.fusionDecomposition sectors j k).incl
    p) ≫
        (symmetricLaws.swapIso (repHSProjector cylinders sectors i) (symmetricLaws.pairHSProjector sectors
          j k)).hom =
      (symmetricLaws.swapSector sectors i (symmetricLaws.outputSector sectors j k p)).hom ≫
        symmetricLaws.tensorMap ((symmetricLaws.fusionDecomposition sectors j k).incl p) (𝟙 (sectors.rep i)) :=
    symmetricLaws.swapIso_natural (repHSProjector cylinders sectors i) (repHSProjector cylinders sectors
      (symmetricLaws.outputSector sectors j k p))
      (repHSProjector cylinders sectors i) (symmetricLaws.pairHSProjector sectors j k) (𝟙 (sectors.rep i))
        ((symmetricLaws.fusionDecomposition sectors j k).incl p)
  apply Finset.sum_congr rfl
  intro r _
  erw [Linear.smul_comp, Category.assoc, hn, ← Category.assoc, symmetricLaws.tensoratorComponent_exchange
    sectors tensorators unitorLaws twistLaws ht,
    symmetricLaws.exchangeSign_fusion, Linear.smul_comp, smul_comm]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
