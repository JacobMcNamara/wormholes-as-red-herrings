module

public import Wormholes.ResolutionTrace
public import Wormholes.SwapTrace
public import Wormholes.UnitExchangeEquations

/-!
# The signed trace of the exchange matrix

Computing the same inner product first in an orthogonal resolution and
then by closing the geometric swap gives the trace needed to conjugate
the source exchange to the super flip.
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

variable (twistLaws : boundaryOps.TwistLaws)

theorem exchangeSign_comm (i j : sectors.Index) :
    symmetricLaws.exchangeSign sectors twistLaws i j = symmetricLaws.exchangeSign sectors twistLaws j i := by
  simp only [exchangeSign, and_comm]

theorem exchangeSign_self (i : sectors.Index) :
    symmetricLaws.exchangeSign sectors twistLaws i i = symmetricLaws.sign twistLaws sectors i := by
  rcases symmetricLaws.sign_cases twistLaws sectors i with h | h <;> norm_num [exchangeSign, h]

theorem swapMatrix_weighted_trace (i : sectors.Index) :
    (∑ p : symmetricLaws.FusionBasisIndex sectors i i, symmetricLaws.swapMatrix sectors i i p p *
      (sectors.d cylinders (symmetricLaws.outputSector sectors i i p) : ℂ)) =
    symmetricLaws.exchangeSign sectors twistLaws i i * (sectors.d cylinders i : ℂ) := by
  obtain ⟨a, ha⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders (sectors.minimal i)
  let Y := symmetricLaws.pairObj sectors i i
  let b : bordisms.HSHom partitionFunction Y.obj Y.obj := disjointUnion.tensor partitionFunction _ _ _ _ a a
  have hb : regularL partitionFunction traceFolds b = Y.projector :=
    symmetricLaws.ketBoundaryIsos.partialComposition.product_represented partitionFunction traceFolds
      symmetricLaws.coherent.gluing _ _ ha ha
  have hfix : Y.projector Y.obj b = b :=
    regularL_injective partitionFunction traceFolds cylinders
      ((projector_subvector partitionFunction traceFolds Y.isProjector Y.isProjector.under_self
        Y.isProjector hb).trans hb.symm)
  have hs : (symmetricLaws.swapSector sectors i i).hom.val Y.obj b =
      symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction Y.obj (boundaryOps.swap (sectors.rep i).obj
        (sectors.rep i).obj) b := by
    change symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction Y.obj _ (Y.projector Y.obj b) = _
    rw [hfix]
    rfl
  have hw (l : sectors.Index) : (sectors.d cylinders l : ℂ) = (sectors.sectorDimension cylinders l : ℂ) := by
    rw [← sectors.d_eq_sectorDimension cylinders (symmetricLaws.integralSectorDimensions sectors),
      Complex.ofReal_natCast]
  simp only [hw, symmetricLaws.exchangeSign_self]
  exact ((symmetricLaws.resolution sectors i i).trace_matrix cylinders (symmetricLaws.swapSector sectors i
    i).hom b hb).symm.trans
    ((congrArg (inner ℂ b) hs).trans (symmetricLaws.swap_trace twistLaws sectors i a ha))

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
