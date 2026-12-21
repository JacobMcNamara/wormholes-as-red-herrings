module

public import Wormholes.BUBarSumMap
public import Wormholes.BUDoubleConjugationEquiv
public import Wormholes.BUNorm

/-!
# Full faithfulness of conjugation on arbitrary Hilbert sums

Pull back the entire bounded operator before passing to entries. A
uniform bound on individual entries alone would not suffice. Both
inverse equations can then be tested by single-summand compression.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Classical Topology

namespace Wormholes.TracePairingData.CBU

open BoundaryOps BoundaryOps.SymmetricLaws

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : BUSum.{w} bordisms partitionFunction traceFolds}

def unbarSumFamily (f : barSum kets X ⟶ barSum kets Y) : BUSum.Family X Y :=
  boundedSumFamily (M := ‖f‖) (fun A =>
    (antiTransport (sumOverlap symmetricLaws unitorLaws X A) (sumOverlap symmetricLaws unitorLaws Y A)).symm
      (f.val (kets.bar A)))
    (fun A => by rw [LinearIsometryEquiv.norm_map]; exact BUSum.norm_at_le f _)

theorem unbarSumFamily_matrix (f : barSum kets X ⟶ barSum kets Y) (i : X.Index) (j : Y.Index) :
    BUSum.matrix (unbarSumFamily symmetricLaws unitorLaws f) i j =
      (unconjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (X.summand i) (Y.summand j)
        (BUSum.entry f i j)).val := by
  funext A
  apply ContinuousLinearMap.ext
  intro x
  rw [BUSum.matrix_apply, unbarSumFamily, boundedSumFamily_apply, antiTransport_symm,
    antiTransport_apply, LinearIsometryEquiv.symm_symm, sumOverlap_single, sumOverlap_symm_apply]
  rfl

def unbarSumMap (f : barSum kets X ⟶ barSum kets Y) : X ⟶ Y :=
  ⟨unbarSumFamily symmetricLaws unitorLaws f, (BUSum.mem_arrows_iff _).mpr (by
    intro i j
    rw [unbarSumFamily_matrix]
    exact (unconjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (X.summand i) (Y.summand j)
      (BUSum.entry f i j)).property)⟩

theorem unbarSumMap_at (f : barSum kets X ⟶ barSum kets Y) (A : Obj) :
    (unbarSumMap symmetricLaws unitorLaws f).val A =
      (antiTransport (sumOverlap symmetricLaws unitorLaws X A) (sumOverlap symmetricLaws unitorLaws Y A)).symm
        (f.val (kets.bar A)) := rfl

theorem unbarSumMap_entry (f : barSum kets X ⟶ barSum kets Y) (i : X.Index) (j : Y.Index) :
    BUSum.entry (unbarSumMap symmetricLaws unitorLaws f) i j =
      unconjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (X.summand i) (Y.summand j)
        (BUSum.entry f i j) :=
  Subtype.ext (unbarSumFamily_matrix symmetricLaws unitorLaws f i j)

theorem unbarSumMap_barSumMap (f : X ⟶ Y) :
    unbarSumMap symmetricLaws unitorLaws (barSumMap symmetricLaws unitorLaws f) = f := by
  apply BUSum.entry_ext
  intro i j
  rw [unbarSumMap_entry, barSumMap_entry, unconjugateVn_conjugateVn]

theorem barSumMap_unbarSumMap (f : barSum kets X ⟶ barSum kets Y) :
    barSumMap symmetricLaws unitorLaws (unbarSumMap symmetricLaws unitorLaws f) = f := by
  apply BUSum.entry_ext
  intro i j
  rw [barSumMap_entry, unbarSumMap_entry, conjugateVn_unconjugateVn]

theorem barSumMap_bar (f : X ⟶ Y) (A : Obj) :
    (barSumMap symmetricLaws unitorLaws f).val (kets.bar A) =
      antiTransport (sumOverlap symmetricLaws unitorLaws X A) (sumOverlap symmetricLaws unitorLaws Y A)
        (f.val A) := by
  apply (antiTransport (sumOverlap symmetricLaws unitorLaws X A) (sumOverlap symmetricLaws unitorLaws Y
    A)).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, ← unbarSumMap_at, unbarSumMap_barSumMap]

theorem barSumMap_norm (f : X ⟶ Y) : ‖barSumMap symmetricLaws unitorLaws f‖ = ‖f‖ := by
  apply le_antisymm
  · apply BUSum.norm_le _ (norm_nonneg _)
    intro A
    rw [barSumMap_at, LinearIsometryEquiv.norm_map]
    exact BUSum.norm_at_le f _
  · apply BUSum.norm_le _ (norm_nonneg _)
    intro A
    have h := BUSum.norm_at_le (barSumMap symmetricLaws unitorLaws f) (kets.bar A)
    rwa [barSumMap_bar, LinearIsometryEquiv.norm_map] at h

def barSumEquiv (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    (X ⟶ Y) ≃ₗᵢ⋆[ℂ] (barSum kets X ⟶ barSum kets Y) where
  toFun := barSumMap symmetricLaws unitorLaws
  invFun := unbarSumMap symmetricLaws unitorLaws
  left_inv := unbarSumMap_barSumMap symmetricLaws unitorLaws
  right_inv := barSumMap_unbarSumMap symmetricLaws unitorLaws
  map_add' := barSumMap_add symmetricLaws unitorLaws
  map_smul' := barSumMap_smul symmetricLaws unitorLaws
  norm_map' := barSumMap_norm symmetricLaws unitorLaws

def barSumFunctor : BUSum.{w} bordisms partitionFunction traceFolds ⥤ BUSum.{w} bordisms partitionFunction
    traceFolds where
  obj := barSum kets
  map := barSumMap symmetricLaws unitorLaws
  map_id := barSumMap_id symmetricLaws unitorLaws
  map_comp := barSumMap_comp symmetricLaws unitorLaws

end Wormholes.TracePairingData.CBU
