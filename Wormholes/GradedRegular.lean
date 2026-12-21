module

public import Wormholes.SignedWords
public import Wormholes.PowerProjection

/-!
# The geometric trace on every power of a simple object

An identity of complex numbers, including in odd sectors. This step
uses only the regular Hilbert space and the source permutation laws.
The signs in the graded word representation are the intrinsic signs
of the source sectors.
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


variable (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)

theorem gradedWord_regular (a : bordisms.HSHom partitionFunction (sectors.rep i).obj (sectors.rep i).obj)
    (ha : regularL partitionFunction traceFolds a = (sectors.rep i).projector) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (gradedWord (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) n σ).trace =
      inner ℂ (disjointUnion.tensorPower spatial a n)
        ((symmetricLaws.perms (sectors.rep i).obj).act symmetricLaws.ketBoundaryIsos partitionFunction n σ
          (disjointUnion.tensorPower spatial a n)) := by
  let A := (sectors.rep i).obj
  let T := symmetricLaws.perms A
  have hs : (sectors.d cylinders i : ℝ) = ‖a‖ ^ 2 :=
    (sectors.d_eq_sectorDimension cylinders (symmetricLaws.integralSectorDimensions sectors) i).trans
      ((sectors.rep i).dimension_eq cylinders (sectors.minimal i) a ha)
  have ht : symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.twist A) a =
    symmetricLaws.sign twistLaws sectors i • a :=
    symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar_apply partitionFunction symmetricLaws.glue traceFolds
      symmetricLaws.swaps.invol twistLaws.natural
      (sectors.rep i) (sectors.minimal i) a ha
  refine gradedWord_trace (fun m => bordisms.HSHom partitionFunction (disjointUnion.powerObj spatial A m)
    (disjointUnion.powerObj spatial A m))
    (sectors.d cylinders i) (symmetricLaws.sign twistLaws sectors i) (symmetricLaws.sign_sq twistLaws sectors i)
    (T.act symmetricLaws.ketBoundaryIsos partitionFunction) (T.act_one symmetricLaws.ketBoundaryIsos
      partitionFunction symmetricLaws.posts)
    (T.act_mul symmetricLaws.ketBoundaryIsos partitionFunction symmetricLaws.posts)
      (disjointUnion.tensorPower spatial a) (spatial.emptyKet_norm partitionFunction) ?_
    (T.cross partitionFunction traceFolds symmetricLaws.posts symmetricLaws.coherent symmetricLaws.trace
      symmetricLaws.swaps symmetricLaws.dualityAndSymmetry (sectors.minimal i).1 a ha
      (symmetricLaws.sign twistLaws sectors i) ht) n σ
  intro m τ
  rw [hs]
  exact T.fixed symmetricLaws.ketBoundaryIsos partitionFunction symmetricLaws.posts a m τ

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
