module

public import Wormholes.PartialTransposeIdentity
public import Wormholes.PartialTraceLaws

/-!
# Partial transpose commutes with the adjoint

Use the product formula with one factor equal to the identity,
and cancel the real nonzero scalar e from its partial transpose.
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
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)
  {W J : ProjectorImage bordisms partitionFunction traceFolds} (w : W.HSProjector) (j : J.HSProjector)

def SelfSwap : Prop := ∀ {X : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector),
  (symmetricLaws.headSwap v v x).inv = (symmetricLaws.headSwap v v x).hom

theorem selfSwap_of_inverse
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B)) :
    symmetricLaws.SelfSwap v := by
  intro A a
  apply (cancel_epi (symmetricLaws.headSwap v v a).hom).mp
  rw [Iso.hom_inv_id, symmetricLaws.headSwap_invol v v a hi]

variable {e : ℂ} (ht : symmetricLaws.PartialTraceOfSymmetry v e) (hi : symmetricLaws.SelfSwap v)
  (hc : symmetricLaws.DualityTensorIdentity v v) (hs : symmetricLaws.SwapSquare v v)

include ht hi in
theorem closeInside_id_right (p : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.closeInside y x v v (symmetricLaws.crossed v x (imageDagger partitionFunction traceFolds p)
        (imageDagger partitionFunction traceFolds (𝟙 (symmetricLaws.prod V X)))) =
          e • imageDagger partitionFunction traceFolds p := by
  have hh := symmetricLaws.leftTrace_natural (symmetricLaws.prodHSProjector v y)
    (symmetricLaws.prodHSProjector v y) v
    (symmetricLaws.prodHSProjector v y) (symmetricLaws.prodHSProjector v x) (𝟙 _)
      (symmetricLaws.headSwap v v y).inv (imageDagger partitionFunction traceFolds p)
  rw [ht y, hi y] at hh
  simp only [tensorMap, TensorData.PartialComposition.tensorHom_id, Category.id_comp, Linear.smul_comp] at hh
  rw [closeInside, crossed, imageDagger_invol, hi x]
  simp only [tensorMap, TensorData.PartialComposition.tensorHom_id, Category.comp_id, Category.assoc]
  have hx : (symmetricLaws.headSwap v v x).hom ≫ (symmetricLaws.headSwap v v x).hom = 𝟙 _ := by
    exact (congrArg (fun t => (symmetricLaws.headSwap v v x).hom ≫ t) (hi x).symm).trans
      (symmetricLaws.headSwap v v x).hom_inv_id
  rw [hx, Category.comp_id]
  exact hh

include ht hi hc hs in
theorem partialTranspose_dagger (hr : star e = e) (he : e ≠ 0)
    (p : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.partialTranspose y x v (imageDagger partitionFunction traceFolds p) =
      imageDagger partitionFunction traceFolds (symmetricLaws.partialTranspose x y v p) := by
  have h := symmetricLaws.partialTranspose_product y x v x hc hs p (𝟙 _)
  rw [symmetricLaws.closeInside_id_right x y v ht hi p, symmetricLaws.partialTranspose_smul,
    symmetricLaws.partialTranspose_id x v ht hc hs hr,
    Linear.comp_smul, Category.comp_id] at h
  exact smul_right_injective _ he h


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
