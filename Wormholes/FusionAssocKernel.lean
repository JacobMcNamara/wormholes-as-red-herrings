module

public import Wormholes.PathEvaluation
public import Wormholes.AssocExpansion
public import Wormholes.KernelEquations

/-!
# Associativity from the two resolutions of a triple product
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


open MorphismDiagrams
namespace SectorInsertions
variable {symmetricLaws sectors} {s : Finset (sectors.Index × sectors.Index)}
  (insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s))

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) =
    boundaryOps.ident (disjointUnion.obj A B))
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
  (ha : insertions.GradedBasis twistLaws)
  (i j k : sectors.Index) (h₁ : i ∈ symmetricLaws.sectorsInEquations sectors s)
    (h₂ : j ∈ symmetricLaws.sectorsInEquations sectors s)
  (h₃ : k ∈ symmetricLaws.sectorsInEquations sectors s)
  (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) (c : FiberIndex cylinders sectors k)
  (p q : insertions.IndexAtBase)

local notation "φ" => insertions.pathAmplitude unitorLaws i j k h₁ h₂ h₃ a b c

attribute [local irreducible] TensorInsertion.fusionOp TensorInsertion.tripleOp MorphismDiagrams.kernelSpan
include tri hi hp hh ha

private theorem pathAmplitude_component (r : symmetricLaws.RightPaths sectors i j k)
    (hr : symmetricLaws.rightLabel sectors i j k r ∈ symmetricLaws.sectorsInEquations sectors s)
      (z : FiberIndex cylinders sectors (symmetricLaws.rightLabel sectors i j k r))
    (l : symmetricLaws.LeftPaths sectors i j k) (h₄ : (i,j) ∈ s) (h₅ :
      (symmetricLaws.outputSector sectors i j l.1,k) ∈ s) :
    φ (symmetricLaws.rightLabel sectors i j k r) hr z p q (symmetricLaws.assocComponent sectors i j k r l) =
    if hz : z.val < sectors.d cylinders (symmetricLaws.leftLabel sectors i j k l) then
      ∑ d : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors i j l.1),
        symmetricLaws.assocMatrix sectors i j k r l *
          insertions.overlap ((insertions.pairAt unitorLaws (symmetricLaws.entryIndex sectors
            (symmetricLaws.outputSector sectors i j l.1) k l.2 ⟨z.val,hz⟩ d c)).forward
            ((insertions.pairAt unitorLaws (symmetricLaws.entryIndex sectors i j l.1 d a b)).forward p)) q
    else 0 := by
  by_cases h : symmetricLaws.rightLabel sectors i j k r = symmetricLaws.leftLabel sectors i j k l
  · have hz : z.val < sectors.d cylinders (symmetricLaws.leftLabel sectors i j k l) := h ▸ z.isLt
    have hl := symmetricLaws.sectorsInEquations_output sectors (symmetricLaws.outputSector sectors i j l.1,k)
      h₅ l.2
    rw [dite_eq_left hz, symmetricLaws.assocComponent_eq sectors i j k r l h,
      insertions.pathAmplitude_smul, insertions.pathAmplitude_cast unitorLaws i j k h₁ h₂ h₃ a b c _ hr z p
        q _ hl h hz,
      insertions.pathAmplitude_left unitorLaws twistLaws tri hi hp hh ha i j k h₁ h₂ h₃ a b c p q l h₄ h₅ hl,
      Finset.mul_sum]
  · rw [symmetricLaws.assocComponent_zero sectors i j k r l h, insertions.pathAmplitude_zero]
    split
    · simp only [symmetricLaws.assocMatrix_zero sectors i j k r l (Ne.symm h), zero_mul, Finset.sum_const_zero]
    · rfl

/-- A single equation needs both inner blocks, the indicated right outer block,
and the finitely many outer blocks in the resolution of the left input pair. -/
theorem kernelCoherence_assoc (r : symmetricLaws.RightPaths sectors i j k)
    (z : FiberIndex cylinders sectors (symmetricLaws.rightLabel sectors i j k r))
    (hij : (i,j) ∈ s) (hjk : (j,k) ∈ s)
    (hl : ∀ l : symmetricLaws.FusionBasisIndex sectors i j, (symmetricLaws.outputSector sectors i j l,k) ∈ s)
    (hr : (i,symmetricLaws.outputSector sectors j k r.1) ∈ s) :
    insertions.kernelCoherence unitorLaws (symmetricLaws.assocEquation sectors i j k r z a b c) p q := by
  let h₁ := symmetricLaws.sectorsInEquations_left sectors (i,j) hij
  let h₂ := symmetricLaws.sectorsInEquations_right sectors (i,j) hij
  let h₃ := symmetricLaws.sectorsInEquations_right sectors (j,k) hjk
  let hv := symmetricLaws.sectorsInEquations_output sectors (i,symmetricLaws.outputSector sectors j k r.1) hr r.2
  rw [insertions.kernelCoherence_assoc_iff,
    ← insertions.pathAmplitude_right unitorLaws twistLaws tri hi hp hh ha i j k h₁ h₂ h₃ a b c p q r hjk hr hv z,
    ← symmetricLaws.assocComponent_sum sectors i j k r, insertions.pathAmplitude_sum]
  exact Finset.sum_congr rfl fun l _ =>
    (insertions.pathAmplitude_component unitorLaws twistLaws tri hi hp hh ha i j k h₁ h₂ h₃ a b c p q r hv
      z l hij (hl l.1)).symm


end SectorInsertions
end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
