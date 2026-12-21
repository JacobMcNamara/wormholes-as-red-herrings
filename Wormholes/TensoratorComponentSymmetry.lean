module

public import Wormholes.TensoratorComponents
public import Wormholes.LinearSolutions

/-!
# Symmetry of the tensorator in components

For fixed input basis vectors, the scalar equations for symmetry
are equivalent to the graded exchange of the morphisms ρ → μ ⊔ ν
in (9.11). A summand with a different output sector contributes zero,
even if its basis has a vector with the same index.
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
  (tensorators : symmetricLaws.TensoratorMatrices sectors)

/-- A scalar coefficient of the swapped column is the finite sum appearing
in the corresponding exchange equation. -/
theorem tensoratorComponent_swap_scalar (i j : sectors.Index) (a : FiberIndex cylinders sectors i)
    (b : FiberIndex cylinders sectors j)
    (q : symmetricLaws.FusionBasisIndex sectors j i) (z : FiberIndex cylinders sectors
      (symmetricLaws.outputSector sectors j i q)) :
    sectors.scalar cylinders ((symmetricLaws.tensoratorComponent sectors tensorators i j a b
      (symmetricLaws.outputSector sectors j i q) z ≫ (symmetricLaws.swapSector sectors i j).hom) ≫
        (symmetricLaws.fusionDecomposition sectors j i).retr q) =
      ∑ p : symmetricLaws.FusionBasisIndex sectors i j, if hz : z.val < sectors.d cylinders
        (symmetricLaws.outputSector sectors i j p) then
        symmetricLaws.swapMatrix sectors i j q p * (symmetricLaws.entryIndex sectors i j p ⟨z.val,
          hz⟩ a b).eval tensorators else 0 := by
  rw [Category.assoc, tensoratorComponent, (symmetricLaws.fusionDecomposition sectors i j).scalar_map_column]
  apply Finset.sum_congr rfl
  intro p _
  change (if h : symmetricLaws.outputSector sectors j i q = symmetricLaws.outputSector sectors i j p then
      (symmetricLaws.entryIndex sectors i j p (Fin.cast (congrArg (sectors.d cylinders) h) z) a b).eval
        tensorators *
        symmetricLaws.swapMatrix sectors i j q p else 0) = _
  by_cases h : symmetricLaws.outputSector sectors j i q = symmetricLaws.outputSector sectors i j p
  · have hz := z.isLt.trans_le (congrArg (sectors.d cylinders) h).le
    rw [dite_eq_left h, dite_eq_left hz, mul_comm]
    rfl
  · rw [dite_eq_right h]
    split
    · rw [symmetricLaws.swapMatrix_zero sectors i j q p (Ne.symm h), zero_mul]
    · rfl

/-- Exchange at every output occurrence is equivalent to exchange on
arrows from all simple representatives. -/
theorem swapEquations_iff_tensoratorComponent_exchange (twistLaws : boundaryOps.TwistLaws) (i j : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) :
    (∀ q z, (symmetricLaws.swapEquation sectors twistLaws i j q z a b).Holds tensorators) ↔
      ∀ m z, symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫
        (symmetricLaws.swapSector sectors i j).hom =
        symmetricLaws.exchangeSign sectors twistLaws i j • symmetricLaws.tensoratorComponent sectors
          tensorators j i b a m z := by
  constructor
  · intro hs m z
    apply (symmetricLaws.fusionDecomposition sectors j i).hom_ext_scalar cylinders
    intro q hq
    change m = symmetricLaws.outputSector sectors j i q at hq
    subst m
    erw [symmetricLaws.tensoratorComponent_swap_scalar sectors tensorators i j a b q z, Linear.smul_comp,
      sectors.scalar_smul,
      symmetricLaws.tensoratorComponent_scalar sectors tensorators j i b a _ z q rfl]
    exact (symmetricLaws.swapEquation_iff sectors twistLaws i j q z a b tensorators).mp (hs q z)
  · intro he q z
    rw [symmetricLaws.swapEquation_iff, ← symmetricLaws.tensoratorComponent_swap_scalar, he, Linear.smul_comp,
      sectors.scalar_smul,
      symmetricLaws.tensoratorComponent_scalar sectors tensorators j i b a _ z q rfl]
    rfl

theorem tensoratorComponent_exchange (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
    (hT : tensorators ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws)
    (i j : sectors.Index) (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (m : sectors.Index) (z : FiberIndex cylinders sectors m) :
    symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫
      (symmetricLaws.swapSector sectors i j).hom =
      symmetricLaws.exchangeSign sectors twistLaws i j • symmetricLaws.tensoratorComponent sectors tensorators
        j i b a m z :=
  (symmetricLaws.swapEquations_iff_tensoratorComponent_exchange sectors tensorators twistLaws i j a b).mp
    (fun q z => hT.2.2 i j q z a b) m z

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
