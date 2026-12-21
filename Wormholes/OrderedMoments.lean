module

public import Wormholes.OrderedPolynomials
public import Wormholes.SquarePSD

/-!
# A positive functional and the remaining mean-square conditions

Gram, unit, and exchange residuals have vanishing mean square under
the constructed functional. The ordered associativity residuals have
vanishing mean. Requiring their mean squares to vanish as well is
equivalent to existence of a solution of the full tensorator system.
A finite version uses one linear equality on a positive moment matrix.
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


open ComplexCoordinates

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)

theorem coherentTensorators_iff_squarePSD :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      SquarePSD (symmetricLaws.generators sectors unitorLaws twistLaws) :=
  (symmetricLaws.coherentTensorators_iff_real_point sectors unitorLaws twistLaws).trans
    (real_point_iff_squarePSD _ (symmetricLaws.residue_bound sectors unitorLaws twistLaws))

variable (ord : LinearOrder sectors.Index) (tri : boundaryOps.Triangles)
  (hc : boundaryOps.CyclicLaw) (hr : boundaryOps.ReversalLaw)

/-- Variance zero for every linear and Gram relation. -/
def BasicMoments (L : ComplexCoordinates.Poly (symmetricLaws.TensoratorEntryIndex sectors) →ₗ[ℝ] ℝ) : Prop :=
  L 1 = 1 ∧ (∀ p, 0 ≤ L (p * p)) ∧ ∀ q ∈ symmetricLaws.basicGenerators sectors unitorLaws twistLaws,
    L (q * q) = 0

include tri in
theorem ordered_first_moments
    (inv : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B))
    (h : ∀ A, boundaryOps.comp (boundaryOps.swap spatial.empty A) (boundaryOps.unitL A) = boundaryOps.unitR A) :
    ∃ L, symmetricLaws.BasicMoments sectors unitorLaws twistLaws L ∧
      ∀ q ∈ components (symmetricLaws.orderedResiduals sectors ord), L q = 0 := by
  obtain ⟨L,h1,hpos,hz,hm⟩ := symmetricLaws.unshifted_moments sectors unitorLaws twistLaws tri inv h
  exact ⟨L,⟨h1,hpos,fun q hq => hm q (fun T ht => symmetricLaws.basic_zero sectors unitorLaws twistLaws T
    ht q hq) q⟩,
    fun q hq => hz q (symmetricLaws.ordered_subset sectors unitorLaws twistLaws ord (Or.inr hq))⟩

include tri hc hr

theorem coherentTensorators_iff_ordered_squarePSD :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      SquarePSD (symmetricLaws.orderedGenerators sectors unitorLaws twistLaws ord) :=
  (symmetricLaws.coherentTensorators_iff_ordered_point sectors unitorLaws twistLaws ord tri hc hr).trans
    (real_point_iff_squarePSD _ (symmetricLaws.ordered_bound sectors unitorLaws twistLaws ord))

theorem coherentTensorators_iff_ordered_moments :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      ∃ L, symmetricLaws.BasicMoments sectors unitorLaws twistLaws L ∧
        ∀ q ∈ components (symmetricLaws.orderedResiduals sectors ord), L (q * q) = 0 := by
  constructor
  · intro h
    obtain ⟨L,h1,hpos,hm⟩ := (symmetricLaws.coherentTensorators_iff_moments sectors unitorLaws twistLaws).mp h
    have he (q) (hq : q ∈ symmetricLaws.orderedGenerators sectors unitorLaws twistLaws ord) : L (q * q) = 0 :=
      hm q q (symmetricLaws.ordered_subset sectors unitorLaws twistLaws ord hq)
    exact ⟨L,⟨h1,hpos,fun q hq => he q (Or.inl hq)⟩,fun q hq => he q (Or.inr hq)⟩
  · rintro ⟨L,⟨h1,hpos,hb⟩,ho⟩
    have he (p q) (hq : q ∈ symmetricLaws.orderedGenerators sectors unitorLaws twistLaws ord) : L (p * q) = 0 :=
      moment_null_mul L p q (fun _ => hpos _) (hq.elim (hb q) (ho q))
    apply (symmetricLaws.coherentTensorators_iff_ordered_point sectors unitorLaws twistLaws ord tri hc hr).mpr
    apply (real_point_iff_no_certificate _ (symmetricLaws.ordered_bound sectors unitorLaws twistLaws ord)).mpr
    exact no_certificate_of_moments _ (fun _ hf _ =>
      ⟨L,h1,fun p _ => hpos p,fun p _ q hq => he p q (hf hq)⟩)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
