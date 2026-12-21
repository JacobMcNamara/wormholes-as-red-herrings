module

public import Wormholes.TensorPoints
public import Wormholes.BoundedRealPoint
public import Wormholes.FinitePSD

/-!
# A semidefinite criterion for the full matrix problem

The bounds needed for a real point are consequences of the Gram equations.
These results use all scalar equations, so they do not require the additional
source symmetries used to reduce the number of associativity tests.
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

theorem coherentTensorators_iff_no_certificate :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      ¬ ∃ p : ComplexCoordinates.Poly (symmetricLaws.TensoratorEntryIndex sectors), IsSumSq p ∧ 1 +
        p ∈ symmetricLaws.relations sectors unitorLaws twistLaws :=
  (symmetricLaws.coherentTensorators_iff_real_point sectors unitorLaws twistLaws).trans
    (real_point_iff_no_certificate _ (symmetricLaws.residue_bound sectors unitorLaws twistLaws))

theorem coherentTensorators_iff_finitePSD :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      FinitePSD (symmetricLaws.generators sectors unitorLaws twistLaws) := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := (symmetricLaws.coherentTensorators_iff_real_point sectors unitorLaws twistLaws).mp h
    exact finitePSD_of_zero _ v hv
  · intro h
    exact (symmetricLaws.coherentTensorators_iff_no_certificate sectors unitorLaws twistLaws).mpr
      (no_certificate_of_finitePSD _ h)

theorem coherentTensorators_iff_moments :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      ∃ L : ComplexCoordinates.Poly (symmetricLaws.TensoratorEntryIndex sectors) →ₗ[ℝ] ℝ,
        L 1 = 1 ∧ (∀ p, 0 ≤ L (p * p)) ∧
          ∀ p, ∀ q ∈ symmetricLaws.generators sectors unitorLaws twistLaws, L (p * q) = 0 := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := (symmetricLaws.coherentTensorators_iff_real_point sectors unitorLaws twistLaws).mp h
    refine ⟨(MvPolynomial.aeval v).toLinearMap, map_one (MvPolynomial.aeval v), ?_, ?_⟩
    · intro p
      change 0 ≤ MvPolynomial.eval v (p * p)
      rw [map_mul]
      exact mul_self_nonneg _
    · intro p q hq
      exact hv _ (Ideal.mul_mem_left _ p (Ideal.subset_span hq))
  · rintro ⟨L,h1,hp,hq⟩
    apply (symmetricLaws.coherentTensorators_iff_no_certificate sectors unitorLaws twistLaws).mpr
    exact no_certificate_of_moments (symmetricLaws.generators sectors unitorLaws twistLaws)
      (fun _ hf _ => ⟨L,h1,fun p _ => hp p, fun p _ q h => hq p q (hf h)⟩)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
