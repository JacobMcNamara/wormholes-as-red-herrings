module

public import Wormholes.StepMoments
public import Wormholes.TensoratorTests

/-!
# From the moment equations to coherent tensorators

The hypotheses are identities on individual tests and scalar
equations evaluated at the identity test. They suffice to construct
first a positive moment functional and then the tensorators.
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


open ComplexCoordinates MatrixDiagrams

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
  {I K : Type*} {E V : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (V i)] [Fintype K]
  (diagrams : MatrixDiagrams E V)
  (steps : symmetricLaws.TensoratorEntryIndex sectors × Bool → diagrams.Step K) (x : MatrixTest E V K)
  (hx : x.matrix * x.matrix.conjTranspose = 1)
  (hv : star x.vector ⬝ᵥ x.vector = 1)
  (hi : ∀ i j, (steps i).Interchanges (steps j))
  (hg : ∀ b c d, BothIn (diagrams.relations K)
    (symmetricLaws.gramVec sectors (fun i => (steps i).op) (term x) b c d))

include hx hv hi hg

theorem coherentTensorators_of_steps
    (he : ∀ q : symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws, BothIn (diagrams.relations K)
      (symmetricLaws.coherenceVec sectors (fun i => (steps i).op) (term x) q.val)) :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty := by
  apply (symmetricLaws.coherentTensorators_iff_moments sectors unitorLaws twistLaws).mpr
  exact diagrams.moments_of_steps steps x _ (diagrams.pairing_identityIndex _ _ _ hx hv) hi
    (symmetricLaws.generator_test sectors _ _ _ unitorLaws twistLaws hg he)

theorem coherentTensorators_of_ordered_steps (ord : LinearOrder sectors.Index)
    (tri : boundaryOps.Triangles) (hc : boundaryOps.CyclicLaw) (hr : boundaryOps.ReversalLaw)
    (hb : ∀ q, symmetricLaws.BasicEquation sectors unitorLaws twistLaws q → BothIn (diagrams.relations K)
      (symmetricLaws.coherenceVec sectors (fun i => (steps i).op) (term x) q))
    (ho : ∀ q : symmetricLaws.OrderedTest sectors ord, BothIn (diagrams.relations K)
      (symmetricLaws.coherenceVec sectors (fun i => (steps i).op) (term x) q.val)) :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty := by
  let X := fun i => (steps i).op
  let v := term x
  let N := diagrams.relations K
  have hz (r) (h : r ∈ symmetricLaws.orderedGenerators sectors unitorLaws twistLaws ord) :
    PolynomialTest X v N r 0 := by
    have aux (s : Set (Expr (symmetricLaws.TensoratorEntryIndex sectors))) (hs : ∀ p ∈ s,
      ComplexCoordinates.Tests X v N p (0,0))
        (hr : r ∈ components s) : PolynomialTest X v N r 0 := by
      rcases hr with (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
      · exact (hs p hp).1
      · exact (hs p hp).2
    rcases h with h|h
    · apply aux (symmetricLaws.basicResiduals sectors unitorLaws twistLaws) _ h
      rintro p (⟨b,c,d,rfl⟩ | ⟨q,hq,rfl⟩)
      · exact (symmetricLaws.gramVec_test sectors X v N b c d).vanish (hg b c d)
      · exact (symmetricLaws.coherenceVec_test sectors X v N q).vanish (hb q hq)
    · apply aux (symmetricLaws.orderedResiduals sectors ord) _ h
      rintro p ⟨q,rfl⟩
      exact (symmetricLaws.coherenceVec_test sectors X v N q.val).vanish (ho q)
  obtain ⟨M,h1,hp,hm⟩ := diagrams.moments_of_steps steps x _ (diagrams.pairing_identityIndex _ _ _ hx
    hv) hi hz
  exact (symmetricLaws.coherentTensorators_iff_ordered_moments sectors unitorLaws twistLaws ord tri hc hr).mpr
    ⟨M,⟨h1,hp,fun q hq => hm q q (Or.inl hq)⟩,fun q hq => hm q q (Or.inr hq)⟩

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
