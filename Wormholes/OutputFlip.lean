module

public import Wormholes.SectorFlip
public import Wormholes.SwapInverse
public import Wormholes.AmplifiedUnitary

/-!
# Output action on all occurrences and their vector coordinates

The swap acts by the sector matrix on occurrences, copying the same
coefficient for each coordinate inside a given simple sector.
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

abbrev widths (i j : sectors.Index) (p : (symmetricLaws.fusionDecomposition sectors i j).Index) : ℕ :=
  sectors.d cylinders (symmetricLaws.outputSector sectors i j p)

theorem swapMatrix_support (i j : sectors.Index) :
    ∀ q p, symmetricLaws.widths sectors i j p ≠ symmetricLaws.widths sectors j i q →
      symmetricLaws.swapMatrix sectors i j q p = 0 :=
  fun q p h => symmetricLaws.swapMatrix_zero sectors i j q p (fun he => h (congrArg (sectors.d cylinders) he))

def outputFlip (i j : sectors.Index) : symmetricLaws.TensoratorCodomain sectors i j ≃ₗᵢ[ℂ]
    symmetricLaws.TensoratorCodomain sectors j i :=
  amplifyEquiv (symmetricLaws.widths sectors i j) (symmetricLaws.widths sectors j i)
    (symmetricLaws.swapMatrix sectors i j)
    (symmetricLaws.swapMatrix_support sectors i j) (symmetricLaws.swapMatrix_unitary sectors i j)

theorem outputFlip_inverse
    (inv : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B))
    (i j : sectors.Index) (x : symmetricLaws.TensoratorCodomain sectors i j) :
    symmetricLaws.outputFlip sectors j i (symmetricLaws.outputFlip sectors i j x) = x :=
  amplifyEquiv_inverse (symmetricLaws.widths sectors i j) (symmetricLaws.widths sectors j i)
    (symmetricLaws.swapMatrix sectors i j)
    (symmetricLaws.swapMatrix sectors j i) (symmetricLaws.swapMatrix_support sectors i j)
      (symmetricLaws.swapMatrix_support sectors j i)
    (symmetricLaws.swapMatrix_unitary sectors i j) (symmetricLaws.swapMatrix_unitary sectors j i)
      (symmetricLaws.swapMatrix_comp sectors inv i j) x

theorem outputFlip_trace (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index) :
    LinearMap.trace ℂ _ (symmetricLaws.outputFlip sectors i i).toLinearEquiv.toLinearMap =
      symmetricLaws.exchangeSign sectors twistLaws i i * (sectors.d cylinders i : ℂ) := by
  exact (amplifyEquiv_trace (symmetricLaws.widths sectors i i) (symmetricLaws.swapMatrix sectors i i)
    (symmetricLaws.swapMatrix_support sectors i i) (symmetricLaws.swapMatrix_unitary sectors i i)).trans
      (symmetricLaws.swapMatrix_weighted_trace sectors twistLaws i)

theorem outputFlip_apply (i j : sectors.Index) (x : symmetricLaws.TensoratorCodomain sectors i j)
    (q : symmetricLaws.FusionBasisIndex sectors j i) (z : FiberIndex cylinders sectors
      (symmetricLaws.outputSector sectors j i q)) :
    symmetricLaws.outputFlip sectors i j x ⟨q,z⟩ =
      ∑ p : symmetricLaws.FusionBasisIndex sectors i j, if hz : z.val < sectors.d cylinders
        (symmetricLaws.outputSector sectors i j p)
        then symmetricLaws.swapMatrix sectors i j q p * x ⟨p, ⟨z.val,hz⟩⟩ else 0 :=
  amplifyEquiv_apply (symmetricLaws.widths sectors i j) (symmetricLaws.widths sectors j i)
    (symmetricLaws.swapMatrix sectors i j) (symmetricLaws.swapMatrix_support sectors i j)
      (symmetricLaws.swapMatrix_unitary sectors i j) x ⟨q,z⟩

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
