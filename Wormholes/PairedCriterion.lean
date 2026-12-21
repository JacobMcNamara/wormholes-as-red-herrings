module

public import Wormholes.StepCoordinates
public import Wormholes.DiagramCriterion

/-!
# One pair of operations per complex tensorator entry

The two operations correspond to the entry and its complex conjugate.
Normalization is a test at the empty word. Commutation only requires
a diagram identifying each order of attaching two factors.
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


open MatrixDiagrams

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
  {I K : Type*} {E V : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (V i)] [Fintype K]
  {diagrams : MatrixDiagrams E V}
  (steps : symmetricLaws.TensoratorEntryIndex sectors → diagrams.Step K) (x : MatrixTest E V K)

def realSteps (entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors × Bool) :=
    (steps entryIndex₂.1).coordinate entryIndex₂.2

def realAction (entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors × Bool) :=
    (symmetricLaws.realSteps sectors steps entryIndex₂).op

variable (hx : x.matrix * x.matrix.conjTranspose = 1)
  (hv : star x.vector ⬝ᵥ x.vector = 1)
  (hlin : ∀ i, (steps i).Homogeneous)
  (hswap : ∀ i j s t y,
    diagrams.Matches ((steps i).act s ((steps j).act t y)) ((steps j).act t
      ((steps i).act s y)))
  (hg : ∀ b c d, BothIn (diagrams.relations K) (symmetricLaws.gramVec sectors (symmetricLaws.realAction
    sectors steps) (term x) b c d))

include hlin hswap

theorem realSteps_interchange (i j) :
    (symmetricLaws.realSteps sectors steps i).Interchanges (symmetricLaws.realSteps sectors steps
      j) :=
  (steps i.1).coordinate_interchanges (steps j.1) (hlin i.1) (hlin j.1) (hswap i.1 j.1) _ _

include hx hv hg

theorem coherentTensorators_of_paired_steps
    (he : ∀ q : symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws,
      BothIn (diagrams.relations K) (symmetricLaws.coherenceVec sectors (symmetricLaws.realAction sectors
        steps) (term x) q.val)) :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty :=
  symmetricLaws.coherentTensorators_of_steps sectors unitorLaws twistLaws diagrams (symmetricLaws.realSteps
    sectors steps) x hx hv
    (symmetricLaws.realSteps_interchange sectors steps hlin hswap) hg he

theorem coherentTensorators_of_ordered_paired_steps (ord : LinearOrder sectors.Index)
    (tri : boundaryOps.Triangles) (hc : boundaryOps.CyclicLaw) (hr : boundaryOps.ReversalLaw)
    (hb : ∀ q, symmetricLaws.BasicEquation sectors unitorLaws twistLaws q →
      BothIn (diagrams.relations K) (symmetricLaws.coherenceVec sectors (symmetricLaws.realAction sectors
        steps) (term x) q))
    (ho : ∀ q : symmetricLaws.OrderedTest sectors ord,
      BothIn (diagrams.relations K) (symmetricLaws.coherenceVec sectors (symmetricLaws.realAction sectors
        steps) (term x) q.val)) :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty :=
  symmetricLaws.coherentTensorators_of_ordered_steps sectors unitorLaws twistLaws diagrams
    (symmetricLaws.realSteps sectors steps) x hx hv
    (symmetricLaws.realSteps_interchange sectors steps hlin hswap) hg ord tri hc hr hb ho

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
