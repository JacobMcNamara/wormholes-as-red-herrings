module

public import Wormholes.FusionOpSwap
public import Wormholes.SwapExpansion
public import Wormholes.TensoratorEntryPairing

/-!
# Fusion coefficients of resolved swap components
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

/-- A transported representative inclusion reads the corresponding kernel entry. -/
theorem fusionOp_entry (unitorLaws : boundaryOps.UnitorLaws) (i j : sectors.Index) (hij : (i,j) ∈ s)
    (l : symmetricLaws.FusionBasisIndex sectors i j) (m : sectors.Index)
      (hm : m ∈ symmetricLaws.sectorsInEquations sectors s)
    (hl : m = symmetricLaws.outputSector sectors i j l) (z : FiberIndex cylinders sectors m)
      (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
    (p q : insertions.IndexAtBase) :
    (((insertions.basisAction unitorLaws i (symmetricLaws.sectorsInEquations_left sectors (i,j) hij) a).fusionOp
      (insertions.basisAction unitorLaws j (symmetricLaws.sectorsInEquations_right sectors (i,j) hij) b)
      (insertions.basisAction unitorLaws m hm z) (repHSProjector cylinders sectors i)
        (repHSProjector cylinders sectors j)
      (repHSProjector cylinders sectors m) (insertions.hsProjector insertions.empty) insertions.resolution
      (eqToHom (congrArg sectors.rep hl) ≫ (symmetricLaws.resolution sectors i j).incl l))
      (insertions.diagrams.vec cylinders (symmetricLaws.integralSectorDimensions sectors) insertions.resolution
        p)).val q =
      insertions.overlap ((insertions.pairAt unitorLaws (symmetricLaws.entryIndex sectors i j l
        (Fin.cast (congrArg (sectors.d cylinders) hl) z) a b)).forward p) q := by
  subst m
  simp only [eqToHom_refl, Fin.cast_refl, id_eq]
  erw [Category.id_comp]
  erw [TensorInsertion.fusionOp_vec, vec_apply,
    insertions.pairAt_active unitorLaws (symmetricLaws.entryIndex sectors i j l z a b) hij]
  rfl

/-- The operator for one reverse-swap component has the forward swap coefficient. -/
theorem fusionOp_swapComponent (unitorLaws : boundaryOps.UnitorLaws)
    (hi : ∀ a b, boundaryOps.comp (boundaryOps.swap b a) (boundaryOps.swap a b) = boundaryOps.ident
      (disjointUnion.obj a b))
    (i j : sectors.Index) (hij : (i,j) ∈ s) (hji : (j,i) ∈ s)
    (r : symmetricLaws.FusionBasisIndex sectors j i) (l : symmetricLaws.FusionBasisIndex sectors i j)
    (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors j i r))
      (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
    (p q : insertions.IndexAtBase) :
    (((insertions.basisAction unitorLaws i (symmetricLaws.sectorsInEquations_left sectors (i,j) hij) a).fusionOp
      (insertions.basisAction unitorLaws j (symmetricLaws.sectorsInEquations_right sectors (i,j) hij) b)
      (insertions.basisAction unitorLaws (symmetricLaws.outputSector sectors j i r)
        (symmetricLaws.sectorsInEquations_output sectors (j,i) hji r) z)
      (repHSProjector cylinders sectors i) (repHSProjector cylinders sectors j)
        (repHSProjector cylinders sectors (symmetricLaws.outputSector sectors j i r))
      (insertions.hsProjector insertions.empty) insertions.resolution (symmetricLaws.swapComponent sectors
        i j r l))
      (insertions.diagrams.vec cylinders (symmetricLaws.integralSectorDimensions sectors) insertions.resolution
        p)).val q =
      if hz : z.val < sectors.d cylinders (symmetricLaws.outputSector sectors i j l) then
        symmetricLaws.swapMatrix sectors i j r l *
          insertions.overlap ((insertions.pairAt unitorLaws (symmetricLaws.entryIndex sectors i j l ⟨z.val,hz⟩
            a b)).forward p) q
      else 0 := by
  by_cases hl : symmetricLaws.outputSector sectors j i r = symmetricLaws.outputSector sectors i j l
  · have hz : z.val < sectors.d cylinders (symmetricLaws.outputSector sectors i j l) := by
      simpa only [← hl] using z.isLt
    rw [symmetricLaws.swapComponent_eq sectors hi i j r l hl]
    erw [TensorInsertion.fusionOp_smul,
      LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, star_star, smul_eq_mul,
      insertions.fusionOp_entry unitorLaws i j hij l (symmetricLaws.outputSector sectors j i r)
        (symmetricLaws.sectorsInEquations_output sectors (j,i) hji r) hl z a b p q, dite_eq_left hz]
    rfl
  · have hc : symmetricLaws.swapMatrix sectors i j r l = 0 :=
      symmetricLaws.swapMatrix_zero sectors i j r l (Ne.symm hl)
    rw [symmetricLaws.swapComponent_zero sectors i j r l hl, TensorInsertion.fusionOp_zero,
      LinearMap.zero_apply]
    simp only [Submodule.coe_zero, Pi.zero_apply, hc, zero_mul, dite_eq_ite,
      ite_self]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions
