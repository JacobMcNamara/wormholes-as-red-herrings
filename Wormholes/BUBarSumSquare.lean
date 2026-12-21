module

public import Wormholes.BUBarSumEquiv
public import Wormholes.BUBarSumUnitary

/-!
# Double conjugation on arbitrary Hilbert sums

The square of conjugation on each overlap gives naturality of the
geometric double identification on sums. Its compatibility with a further
conjugation follows independently from the corresponding overlap equation.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : BUSum.{w} bordisms partitionFunction traceFolds}

section Naturality

variable (h : ∀ (A B : Obj) (x : bordisms.HSHom partitionFunction A B),
  auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds A (kets.bar B)
    (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A B x) =
    symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.double B) x)

include h in
theorem sumAuxiliary_sumOverlap (X : BUSum.{w} bordisms partitionFunction traceFolds) (A : Obj)
    (x : X.overlapSpace A) :
    sumAuxiliary symmetricLaws unitorLaws (barSum kets X) A (sumOverlap symmetricLaws unitorLaws X A x) =
      (barSumUnitary symmetricLaws X).val A x :=
  lp.ext (funext fun i => h A (X.summand i) (x i))

include h in
theorem barSumUnitary_natural (f : X ⟶ Y) :
    f ≫ barSumUnitary symmetricLaws Y = barSumUnitary symmetricLaws X ≫ barSumMap symmetricLaws unitorLaws
      (barSumMap symmetricLaws unitorLaws f) := by
  apply BUSum.arrow_ext
  intro A x
  rw [BUSum.comp_apply, BUSum.comp_apply, ← sumAuxiliary_sumOverlap symmetricLaws unitorLaws h Y,
    ← sumAuxiliary_sumOverlap symmetricLaws unitorLaws h X, barSumMap_at, antiTransport_map, barSumMap_bar,
    antiTransport_map]

end Naturality

section Coherence

variable (k : ∀ (A B : Obj) (x : bordisms.HSHom partitionFunction A B),
  hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A (kets.bar (kets.bar B))
    (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.double B) x) =
    symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (kets.bar A) (boundaryOps.double (kets.bar B))
      (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A B x))

include k in
theorem unbarSumMap_barSumUnitary (X : BUSum.{w} bordisms partitionFunction traceFolds) :
    unbarSumMap symmetricLaws unitorLaws (X := X) (Y := barSum kets (barSum kets X))
      (barSumUnitary symmetricLaws (barSum kets X)) =
      barSumUnitary symmetricLaws X := by
  apply BUSum.arrow_ext
  intro A x
  rw [unbarSumMap_at, antiTransport_symm, antiTransport_apply, LinearIsometryEquiv.symm_symm]
  apply (sumOverlap symmetricLaws unitorLaws (barSum kets (barSum kets X)) A).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact lp.ext (funext fun i => (k A (X.summand i) (x i)).symm)

include k in
theorem barSumUnitary_coherent (X : BUSum.{w} bordisms partitionFunction traceFolds) :
    barSumMap symmetricLaws unitorLaws (barSumUnitary symmetricLaws X) = barSumUnitary symmetricLaws
      (barSum kets X) := by
  rw [← unbarSumMap_barSumUnitary symmetricLaws unitorLaws k X, barSumMap_unbarSumMap]

end Coherence

end Wormholes.TracePairingData.CBU
