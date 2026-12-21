module

public import Wormholes.AssociativityUnits

/-!
# Averaging the polynomial residual on the two summation paths

For a nonunit triple the first pair on each path has two nonunit
inputs. It therefore suffices that a product of two entries has
vanishing average whenever the first pair has two nonunit inputs.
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


variable (V : Fin 4 → symmetricLaws.TensoratorMatrices sectors)

def sumQuadratic : symmetricLaws.Quadratic sectors →ₗ[ℂ] ℂ :=
  ∑ l, sectors.quadraticEvaluation cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing (V l)

variable (hV : ∀ e f : symmetricLaws.TensoratorEntryIndex sectors,
  e.sectorPair.1 ≠ sectors.unitIndex spatial → e.sectorPair.2 ≠ sectors.unitIndex spatial →
    (∑ l, e.eval (V l) * f.eval (V l)) = 0)

include hV in
theorem sumQuadratic_single (entryIndex₁ entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors) (c : ℂ)
    (hi : entryIndex₁.sectorPair.1 ≠ sectors.unitIndex spatial)
      (hj : entryIndex₁.sectorPair.2 ≠ sectors.unitIndex spatial) :
    symmetricLaws.sumQuadratic sectors V (Finsupp.single (entryIndex₁,entryIndex₂) c) = 0 := by
  simp [sumQuadratic, LinearMap.sum_apply, SectorRepresentatives.quadraticEvaluation,
    ← Finset.mul_sum, hV entryIndex₁ entryIndex₂ hi hj]

include hV in
theorem sum_nonunit_assoc (i j k : sectors.Index) (hi : i ≠ sectors.unitIndex spatial)
    (hj : j ≠ sectors.unitIndex spatial) (hk : k ≠ sectors.unitIndex spatial)
    (q : symmetricLaws.RightPaths sectors i j k) (z : FiberIndex cylinders sectors (symmetricLaws.rightLabel
      sectors i j k q))
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (c : FiberIndex cylinders sectors k) :
    (∑ l, ((symmetricLaws.assocEquation sectors i j k q z a b c).value (V l) -
      (symmetricLaws.assocEquation sectors i j k q z a b c).target)) = 0 := by
  have he (p : symmetricLaws.Quadratic sectors) :
      (∑ l, sectors.quadraticEvaluation cylinders symmetricLaws.ketBoundaryIsos.partialComposition
        symmetricLaws.coherent.gluing (V l) p) =
        symmetricLaws.sumQuadratic sectors V p := by rw [sumQuadratic, LinearMap.sum_apply]
  simp only [SectorRepresentatives.MatrixEquation.value_eq_evaluations, assocEquation,
    map_zero, zero_add, sub_zero, he]
  rw [map_sub, map_sum, rightTerm, map_sum]
  apply sub_eq_zero.mpr
  apply Eq.trans (b := (0 : ℂ))
  · apply Finset.sum_eq_zero
    intro p _
    unfold leftTerm
    split
    · rw [map_sum]
      exact Finset.sum_eq_zero fun r _ => symmetricLaws.sumQuadratic_single sectors V hV _ _ _ hi hj
    · exact map_zero _
  · symm
    exact Finset.sum_eq_zero fun r _ => symmetricLaws.sumQuadratic_single sectors V hV _ _ _ hj hk

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
