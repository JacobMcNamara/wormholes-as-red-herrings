module

public import Wormholes.FusionSwapEntry
public import Wormholes.KernelEquations
public import Wormholes.BasisExchange
public import Wormholes.UnitInsertionBasis

/-!
# Graded swap coherence in the intrinsic kernel

Resolve the reverse-swapped output inclusion and use exchange of the
adjoints of the two insertions. The conjugate-linear fusion operator sends the
reverse-swap coefficients to the forward swap matrix entries.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {symmetricLaws : boundaryOps.SymmetricLaws} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
  {s : Finset (sectors.Index × sectors.Index)} (insertions : symmetricLaws.SectorInsertions sectors
    (symmetricLaws.sectorsInEquations sectors s))

open MorphismDiagrams

attribute [local irreducible] MorphismDiagrams.kernelOfHom MorphismDiagrams.eval

/-- Graded basis exchange implies the source swap equation between all samples. -/
theorem kernelCoherence_swap (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
    (tri : boundaryOps.Triangles)
    (hi : ∀ a b, boundaryOps.comp (boundaryOps.swap b a) (boundaryOps.swap a b) = boundaryOps.ident
      (disjointUnion.obj a b))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
      (h : insertions.GradedBasis twistLaws)
    (i j : sectors.Index) (r : symmetricLaws.FusionBasisIndex sectors j i)
    (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors j i r))
      (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
    (hij : (i,j) ∈ s) (hji : (j,i) ∈ s) (p q : insertions.IndexAtBase) :
    insertions.kernelCoherence unitorLaws (symmetricLaws.swapEquation sectors twistLaws i j r z a b) p q := by
  have h_i := symmetricLaws.sectorsInEquations_left sectors (i,j) hij
  have h_j := symmetricLaws.sectorsInEquations_right sectors (i,j) hij
  let C := insertions.basisAction unitorLaws (symmetricLaws.outputSector sectors j i r)
    (symmetricLaws.sectorsInEquations_output sectors (j,i) hji r) z
  have hs := (insertions.basisAction_orthonormal unitorLaws h.orthonormal j h_j).fusionOp_swap
    (insertions.basisAction_orthonormal unitorLaws h.orthonormal i h_i) C (repHSProjector cylinders sectors
      (symmetricLaws.outputSector sectors j i r))
    (insertions.hsProjector insertions.empty) insertions.resolution
    (insertions.basis_exchanges unitorLaws twistLaws tri hi hh h j h_j i h_i) b a
    ((symmetricLaws.resolution sectors j i).incl r)
    (insertions.diagrams.vec cylinders (symmetricLaws.integralSectorDimensions sectors) insertions.resolution p)
  have hr : (symmetricLaws.resolution sectors j i).incl r ≫
      (symmetricLaws.swapIso (repHSProjector cylinders sectors j) (repHSProjector cylinders sectors i)).hom =
      ∑ l, symmetricLaws.swapComponent sectors i j r l :=
    (symmetricLaws.swapComponent_sum sectors i j r).symm
  erw [hr, TensorInsertion.fusionOp_sum, LinearMap.sum_apply] at hs
  have hv := congrArg (fun v : insertions.diagrams.kernelSpan cylinders (symmetricLaws.integralSectorDimensions
    sectors) insertions.resolution
    (insertions.obj insertions.empty) => v.val q) hs
  dsimp only [C] at hv
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul] at hv
  simp_rw [insertions.fusionOp_swapComponent unitorLaws hi i j hij hji] at hv
  have hsign : symmetricLaws.exchangeSign sectors twistLaws j i = symmetricLaws.exchangeSign sectors twistLaws
    i j := by
    simp only [exchangeSign, and_comm]
  rw [hsign] at hv
  erw [TensorInsertion.fusionOp_vec, vec_apply] at hv
  apply (insertions.kernelCoherence_swap_iff unitorLaws twistLaws i j r z a b p q).mpr
  erw [insertions.pairAt_active unitorLaws (symmetricLaws.entryIndex sectors j i r z b a) hji]
  convert hv using 1
  rfl

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions
