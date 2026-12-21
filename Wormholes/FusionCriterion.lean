module

public import Wormholes.TensoratorCoordinates
public import Wormholes.LocalGenerators
public import Wormholes.OperatorMoments

/-!
# Global tensorator solutions from local fusion calculations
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

open ComplexCoordinates

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)

theorem local_test (h : insertions.Checks unitorLaws twistLaws) :
    ∀ q ∈ symmetricLaws.localGenerators sectors unitorLaws twistLaws s, PolynomialTest (insertions.op
      unitorLaws) insertions.start (LinearMap.ker insertions.form) q 0 := by
  have hh (p : Expr (symmetricLaws.TensoratorEntryIndex sectors))
      (hp : (∃ b ∈ s, ∃ c d, p = symmetricLaws.gramResidual sectors b c d) ∨
        (∃ q : symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws, q.val.sectorPairs ⊆ s ∧ p =
          symmetricLaws.coherenceResidual sectors q.val)) :
      Tests (insertions.op unitorLaws) insertions.start (LinearMap.ker insertions.form) p (0,0) := by
    rcases hp with (⟨b,hb,c,d,rfl⟩ | ⟨q,hq,rfl⟩)
    · exact (symmetricLaws.gramVec_test sectors _ _ _ b c d).vanish ((insertions.bothIn_iff _).mpr
        (h.gram b hb c d))
    · exact (symmetricLaws.coherenceVec_test sectors _ _ _ q.val).vanish
        ((insertions.bothIn_iff _).mpr (h.coherence q hq))
  intro q hq
  rcases hq with (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
  · exact (hh p hp).1
  · exact (hh p hp).2

theorem local_moments (h : insertions.Checks unitorLaws twistLaws) :
    ∃ L : ComplexCoordinates.Poly (symmetricLaws.TensoratorEntryIndex sectors) →ₗ[ℝ] ℝ,
      L 1 = 1 ∧ (∀ p, 0 ≤ L (p*p)) ∧
        ∀ p, ∀ q ∈ symmetricLaws.localGenerators sectors unitorLaws twistLaws s, L (p*q) = 0 :=
  moments_of_operators insertions.form (insertions.op unitorLaws) insertions.start (LinearMap.ker
    insertions.form) _
    insertions.form_symm insertions.state_positive insertions.identityIndex_normalized le_rfl
      (insertions.op_symmetric unitorLaws)
    (insertions.commute_pairing unitorLaws twistLaws h) (insertions.local_test unitorLaws twistLaws h)

end SectorInsertions

/-- Different finite sets can use unrelated spaces and choices of diagrams.
No compatibility of those choices as the sets grow is required. -/
theorem coherentTensorators_of_fusion_checks (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
    (h : ∀ s : Finset (sectors.Index × sectors.Index),
      ∃ insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s),
        insertions.Checks unitorLaws twistLaws) :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty := by
  apply symmetricLaws.coherentTensorators_of_local_moments sectors unitorLaws twistLaws
  intro s
  obtain ⟨insertions,hA⟩ := h s
  exact insertions.local_moments unitorLaws twistLaws hA


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
