module

public import Wormholes.BUBordismDegree
public import Wormholes.BUTensorSummandMaps
public import Wormholes.BUTensorWeakSum
public import Wormholes.BUSimpleTensorUnit
public import Wormholes.BUBarTwiceBoundary

/-!
# Additivity of bordism degree under fusion

The statement applies to all homogeneous objects. A nonzero map from
an ambient label of a tensor product has both component maps nonzero,
since the label map factors through their tensor. The conclusion for
simple sectors follows by testing their fusion Hilbert spaces.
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
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds}
  (symmetricLaws : boundaryOps.SymmetricLaws) {a b : boundaryOps.BordismGroup}

local infixr:70 " ⊠ " => CBU.tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing

theorem tensorUnit_degree (boundaryOps : BoundaryOps kets) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) :
    (tensorUnit.{w} spatial partitionFunction traceFolds).HasBordismDegree boundaryOps 0 :=
  embedding_degree boundaryOps partitionFunction traceFolds spatial.empty

theorem IsSector.bordismDegree_unit (boundaryOps : BoundaryOps kets) (partitionFunction :
    PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) :
    (tensorUnit_simple.{w} cylinders spatial partitionFunction traceFolds).bordismDegree boundaryOps = 0 :=
  ((tensorUnit_simple.{w} cylinders spatial partitionFunction traceFolds).hasBordismDegree
    boundaryOps).eq_of_nonzero
    (tensorUnit_degree boundaryOps partitionFunction traceFolds) (tensorUnit_simple.{w} cylinders spatial
      partitionFunction traceFolds).1

theorem HasBordismDegree.tensor (hx : X.HasBordismDegree boundaryOps a)
    (hy : Y.HasBordismDegree boundaryOps b) :
    (X ⊠ Y).HasBordismDegree boundaryOps (a + b) := by
  rintro ⟨i,j⟩ h
  have ht : X.summandToImage i ⊠ₘ Y.summandToImage j ≠ 0 := by
    intro e
    rw [tensorMap_summandToImage] at e
    apply h
    apply (cancel_epi (embeddingTensor symmetricLaws (X.ambient.summandObject i)
      (Y.ambient.summandObject j)).hom).mp
    exact e.trans Limits.comp_zero.symm
  have hi : X.summandToImage i ≠ 0 := by
    intro e
    apply ht
    rw [e, tensorMap_zero_left]
  have hj : Y.summandToImage j ≠ 0 := by
    intro e
    apply ht
    rw [e, tensorMap_zero_right]
  exact congrArg₂ (· + ·) (hx i hi) (hy j hj)

/-- Every simple object in the fusion has the sum of the input classes. -/
theorem IsSector.bordismDegree_fusion (hx : IsSector X) (hy : IsSector Y)
    (hv : IsSector V) {f : V ⟶ X ⊠ Y} (hf : f ≠ 0) :
    hv.bordismDegree boundaryOps = hx.bordismDegree boundaryOps + hy.bordismDegree boundaryOps :=
  (hv.hasBordismDegree boundaryOps).eq_of_nonzero
    ((hx.hasBordismDegree boundaryOps).tensor symmetricLaws (hy.hasBordismDegree boundaryOps)) hf

theorem HasBordismDegree.bar (boundaryGeometry : boundaryOps.BoundaryGeometry)
    (hx : X.HasBordismDegree boundaryOps a) :
    (barObject symmetricLaws boundaryGeometry.unitorLaws X).HasBordismDegree boundaryOps (-a) := by
  rw [hasBordismDegree_iff] at hx ⊢
  intro B f hf
  let e := eqToIso (barObject_embedding.{w} symmetricLaws boundaryGeometry partitionFunction traceFolds B)
  let d : X ≅ barObject symmetricLaws boundaryGeometry.unitorLaws (barObject symmetricLaws
    boundaryGeometry.unitorLaws X) := (geometricBarSquare symmetricLaws boundaryGeometry.unitorLaws).app X
  have h : e.inv ≫ barMap symmetricLaws boundaryGeometry.unitorLaws f ≫ d.inv ≠ 0 := by
    intro he
    have hz : barMap symmetricLaws boundaryGeometry.unitorLaws f = 0 := by
      apply (cancel_mono d.inv).mp
      apply (cancel_epi e.inv).mp
      exact he.trans (by simp)
    exact hf (norm_eq_zero.mp ((barMap_norm symmetricLaws boundaryGeometry.unitorLaws f).symm.trans
      (by rw [hz, norm_zero])))
  have hB := hx (kets.bar B) _ h
  rw [← hB, boundaryOps.bordismClass_bar, neg_neg]

end Wormholes.TracePairingData.CBU
