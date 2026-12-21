module

public import Wormholes.DoubleSweep

/-!
# Partial trace entries for arbitrary tensor degrees

Tracing the common leading letter commutes with power-family evaluation.
The statement allows unequal input and output degrees: in that case
both evaluations vanish.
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
  (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)

attribute [local irreducible] MorphismDiagrams.eval

/-- The sum over a common leading matrix letter evaluates the partial
trace, including rectangular degrees and arbitrary choices of resolutions. -/
theorem powerFamily_trace_entry (T : ∀ n, sectors.Resolution (symmetricLaws.powerObj sectors i n))
    (n m : ℕ) (f : symmetricLaws.powerObj sectors i (m + 1) ⟶ symmetricLaws.powerObj sectors i (n + 1))
    (x : PowerBasisIndex (sectors.d cylinders i) n) (y : PowerBasisIndex (sectors.d cylinders i) m) :
    (∑ c : Fin (sectors.d cylinders i),
      (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).eval cylinders
        (symmetricLaws.integralSectorDimensions sectors) T (n + 1) (m + 1) f
        (Fin.cons c x) (Fin.cons c y)) =
      (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).eval cylinders
        (symmetricLaws.integralSectorDimensions sectors) T n m
        (symmetricLaws.leftTrace (symmetricLaws.powerHSProjector sectors i m)
          (symmetricLaws.powerHSProjector sectors i n)
          (repHSProjector cylinders sectors i) f) x y := by
  by_cases hnm : n = m
  · subst m
    rw [symmetricLaws.powerFamily_eval_diag sectors twistLaws i T (n + 1), symmetricLaws.powerFamily_eval_diag
      sectors twistLaws i T n]
    change wordPartial (sectors.d cylinders i) n (symmetricLaws.powerEval sectors twistLaws i (n + 1) f) x y =
      symmetricLaws.powerEval sectors twistLaws i n (symmetricLaws.powerPartial sectors i n f) x y
    exact (congrArg (fun M => M x y) (symmetricLaws.powerEval_partial sectors twistLaws i n f)).symm
  · rw [symmetricLaws.powerFamily_eval_off sectors twistLaws i T (n + 1) (m + 1) (by omega),
      symmetricLaws.powerFamily_eval_off sectors twistLaws i T n m hnm]
    simp

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
