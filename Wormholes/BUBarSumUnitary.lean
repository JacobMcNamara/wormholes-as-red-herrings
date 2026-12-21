module

public import Wormholes.BUBarSumMap
public import Wormholes.BoundaryMultiplier

/-!
# The geometric double comparison on Hilbert sums

Apply the supplied identification of each boundary with its double conjugate
to every summand. These maps have a common bound of one and intertwine the
right action. Their pointwise inverses give the dagger on the sum.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (symmetricLaws : boundaryOps.SymmetricLaws) (X : BUSum.{w} bordisms partitionFunction traceFolds)

theorem barSumUnitary_bound (A : Obj) (i : X.Index) :
    ‖symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.double (X.summand i)) A‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [symmetricLaws.ketBoundaryIsos.postFamily_apply, LinearIsometryEquiv.norm_map, one_mul]

/-- The arrow realizing the geometric double identification. -/
def barSumUnitary : X ⟶ barSum kets (barSum kets X) :=
  BUSum.mkHom (X := X) (Y := barSum kets (barSum kets X)) (M := 1)
    (fun A => lpMap (fun i : X.Index => symmetricLaws.ketBoundaryIsos.postFamily partitionFunction
      (boundaryOps.double (X.summand i)) A)
      ⟨1, barSumUnitary_bound symmetricLaws X A⟩)
    (fun A => lpMap_norm_le _ _ zero_le_one (barSumUnitary_bound symmetricLaws X A))
    (by
      intro A B V hV x
      apply lp.ext
      funext i
      exact (symmetricLaws.ketBoundaryIsos.postFamily_mem partitionFunction symmetricLaws.glue traceFolds
        (boundaryOps.double (X.summand i))).2 V hV (x i))

@[simp] theorem barSumUnitary_apply (A : Obj) (x : X.overlapSpace A) (i : X.Index) :
    (barSumUnitary symmetricLaws X).val A x i =
      symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.double (X.summand i))
        (x i) := rfl

@[simp] theorem barSumUnitary_dagger_apply (A : Obj) (x : (barSum kets (barSum kets X)).overlapSpace A)
    (i : X.Index) :
    (BUSum.dagger (barSumUnitary symmetricLaws X)).val A x i =
      (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.double (X.summand i))).symm
        (x i) := by
  change (lpMap (fun j : X.Index => symmetricLaws.ketBoundaryIsos.postFamily partitionFunction
    (boundaryOps.double (X.summand j)) A)
    ⟨1, barSumUnitary_bound symmetricLaws X A⟩).adjoint x i = _
  rw [lpMap_adjoint, lpMap_apply]
  exact symmetricLaws.ketBoundaryIsos.postFamily_adjoint_apply partitionFunction (boundaryOps.double
    (X.summand i)) A (x i)

@[simp] theorem barSumUnitary_dagger :
    barSumUnitary symmetricLaws X ≫ BUSum.dagger (barSumUnitary symmetricLaws X) = 𝟙 X := by
  apply BUSum.arrow_ext
  intro A x
  apply lp.ext
  funext i
  rw [BUSum.comp_apply, barSumUnitary_dagger_apply, barSumUnitary_apply,
    LinearIsometryEquiv.symm_apply_apply, BUSum.id_apply]

@[simp] theorem dagger_barSumUnitary :
    BUSum.dagger (barSumUnitary symmetricLaws X) ≫ barSumUnitary symmetricLaws X = 𝟙 (barSum kets
      (barSum kets X)) := by
  apply BUSum.arrow_ext
  intro A x
  apply lp.ext
  funext i
  rw [BUSum.comp_apply, barSumUnitary_apply, barSumUnitary_dagger_apply,
    LinearIsometryEquiv.apply_symm_apply, BUSum.id_apply]

end Wormholes.TracePairingData.CBU
