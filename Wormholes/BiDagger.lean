module

public import Wormholes.BiProduct
public import Wormholes.DoubleFront

/-!
# Adjoints of partial transposes with distinct first factors
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)
  {W J : ProjectorImage bordisms partitionFunction traceFolds} (w : W.HSProjector) (j : J.HSProjector)
  {K : ProjectorImage bordisms partitionFunction traceFolds} (k : K.HSProjector)

theorem biCloseInside_id_right {e : ℂ} (ht : symmetricLaws.PartialTraceOfSymmetry v e)
    (hi : symmetricLaws.SelfSwap v)
    (hx : (symmetricLaws.headSwap w v x).inv = (symmetricLaws.headSwap v w x).hom)
    (p : symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.biCloseInside y x w v v (symmetricLaws.biCrossed w v x (imageDagger partitionFunction
      traceFolds p)
        (imageDagger partitionFunction traceFolds (𝟙 (symmetricLaws.prod V X)))) =
          e • imageDagger partitionFunction traceFolds p := by
  have hh := symmetricLaws.leftTrace_natural (symmetricLaws.prodHSProjector v y)
    (symmetricLaws.prodHSProjector v y) v
    (symmetricLaws.prodHSProjector v y) (symmetricLaws.prodHSProjector w x) (𝟙 _)
      (symmetricLaws.headSwap v v y).inv (imageDagger partitionFunction traceFolds p)
  rw [ht y, hi y] at hh
  simp only [tensorMap, TensorData.PartialComposition.tensorHom_id, Category.id_comp, Linear.smul_comp] at hh
  rw [biCloseInside, biCrossed, imageDagger_invol, hx]
  simp only [tensorMap, TensorData.PartialComposition.tensorHom_id, Category.comp_id, Category.assoc,
    Iso.hom_inv_id]
  exact hh

theorem partialTransposeBetween_dagger {e : ℂ} (h : MorphismDiagrams.CrossingLaws symmetricLaws v e)
    (hx : (symmetricLaws.headSwap w v x).inv = (symmetricLaws.headSwap v w x).hom)
    (hc : symmetricLaws.DualityTensorIdentity w v) (hd : symmetricLaws.DualityTensorIdentity v w)
      (hs : symmetricLaws.BiSwapSquare w v v)
    (p : symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.partialTransposeBetween y x w v (imageDagger partitionFunction traceFolds p) =
      imageDagger partitionFunction traceFolds (symmetricLaws.partialTransposeBetween x y v w p) := by
  have he := symmetricLaws.partialTransposeBetween_product y x w v x v hc h.dualityTensor hd hs p (𝟙 _)
  rw [symmetricLaws.biCloseInside_id_right x y v w h.trace h.invol hx p,
    symmetricLaws.partialTransposeBetween_smul,
    symmetricLaws.partialTransposeBetween_same x x v, symmetricLaws.partialTranspose_id x v h.trace
      h.dualityTensor h.square h.real,
    Linear.comp_smul, Category.comp_id] at he
  exact smul_right_injective _ h.nonzero he


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
