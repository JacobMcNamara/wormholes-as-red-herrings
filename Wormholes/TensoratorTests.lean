module

public import Wormholes.EntryOperators
public import Wormholes.TensorPolynomials

/-!
# Test vectors for the tensorator relations

Each vector is computed with at most two applications of coordinate
operators. Testing polynomial generators thereby reduces to the column
Gram sums and the original linear and quadratic coherence sums.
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

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (operators : symmetricLaws.TensoratorEntryIndex sectors × Bool → Module.End ℝ V) (v : V)

def gramVec (b : sectors.Index × sectors.Index) (c d : sectors.InputIndex cylinders b.1 b.2) : V × V :=
  (∑ r : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing b.1 b.2,
    timesEntry operators (adjointVec operators v ⟨b,r,c⟩) ⟨b,r,d⟩) -
    constantVec v (if c = d then 1 else 0)

def coherenceVec (q : symmetricLaws.TensoratorEquation sectors) : V × V :=
  (∑ e ∈ q.linear.support, timesEntry operators (constantVec v (q.linear e)) e) +
    (∑ p ∈ q.quadratic.support,
      timesEntry operators (timesEntry operators (constantVec v (q.quadratic p)) p.1) p.2) -
    constantVec v q.target

variable (N : Submodule ℝ V)

theorem gramVec_test (b : sectors.Index × sectors.Index) (c d : sectors.InputIndex cylinders b.1 b.2) :
    Tests operators v N (symmetricLaws.gramResidual sectors b c d) (symmetricLaws.gramVec sectors operators
      v b c d) := by
  unfold gramResidual gramVec
  apply Tests.sub _ (Tests.constant _)
  apply Tests.sum
  intro r _
  exact (Tests.adjoint _).entry _

theorem coherenceVec_test (q : symmetricLaws.TensoratorEquation sectors) :
    Tests operators v N (symmetricLaws.coherenceResidual sectors q) (symmetricLaws.coherenceVec sectors
      operators v q) := by
  unfold coherenceResidual coherenceVec
  apply Tests.sub _ (Tests.constant _)
  apply Tests.add
  · apply Tests.sum
    intro e _
    exact (Tests.constant _).entry _
  · apply Tests.sum
    intro p _
    exact ((Tests.constant _).entry _).entry _

/-- Both real components of a vector equation vanish modulo the chosen subspace. -/
def BothIn {V : Type*} [AddCommGroup V] [Module ℝ V] (N : Submodule ℝ V)
    (a : V × V) : Prop := a.1 ∈ N ∧ a.2 ∈ N

theorem generator_test (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
    (hgram : ∀ b c d, BothIn N (symmetricLaws.gramVec sectors operators v b c d))
    (heq : ∀ q : symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws,
      BothIn N (symmetricLaws.coherenceVec sectors operators v q.val))
    (r) (hr : r ∈ symmetricLaws.generators sectors unitorLaws twistLaws) : PolynomialTest operators v N r
      0 := by
  have h (p) (hp : p ∈ symmetricLaws.residuals sectors unitorLaws twistLaws) : Tests operators v N p (0,0) := by
    rcases hp with (⟨b,c,d,rfl⟩ | ⟨q,rfl⟩)
    · exact (symmetricLaws.gramVec_test sectors operators v N b c d).vanish (hgram b c d)
    · exact (symmetricLaws.coherenceVec_test sectors operators v N q.val).vanish (heq q)
  rcases hr with (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
  · exact (h p hp).1
  · exact (h p hp).2

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
