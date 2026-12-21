module

public import Wormholes.PartialTransposeProduct
public import Wormholes.PartialTransposeLinear

/-!
# The partial transpose of the identity

Suppose tracing over one copy of V in the exchange of V and V
gives e times the identity. For e real, the partial transpose
of 1_V ⊔ f is e times f ⊔ 1_{V̄}. For a homogeneous object e is
the statistics sign. We keep the trace hypothesis explicit here.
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

/-- The partial trace of the exchange of two copies of V, tensored with 1_Y, is e · 1_{V ⊔ Y}. -/
def PartialTraceOfSymmetry (e : ℂ) : Prop :=
  ∀ {Y : ProjectorImage bordisms partitionFunction traceFolds} (y : Y.HSProjector),
    symmetricLaws.leftTrace (symmetricLaws.prodHSProjector v y) (symmetricLaws.prodHSProjector v y) v
      (symmetricLaws.headSwap v v y).inv =
      e • 𝟙 (symmetricLaws.prod V Y)

variable {e : ℂ} (ht : symmetricLaws.PartialTraceOfSymmetry v e)
  (hc : symmetricLaws.DualityTensorIdentity v v) (hs : symmetricLaws.SwapSquare v v)

include ht in
theorem closeInside_id_left (q : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    symmetricLaws.closeInside x y v v (symmetricLaws.crossed v x (imageDagger partitionFunction traceFolds
      (𝟙 (symmetricLaws.prod V X)))
        (imageDagger partitionFunction traceFolds q)) = e • q := by
  have hh := symmetricLaws.leftTrace_natural (symmetricLaws.prodHSProjector v y)
    (symmetricLaws.prodHSProjector v y) v
    (symmetricLaws.prodHSProjector v x) (symmetricLaws.prodHSProjector v y) q (symmetricLaws.headSwap v v
      y).inv (𝟙 _)
  rw [ht y] at hh
  simp only [tensorMap, TensorData.PartialComposition.tensorHom_id, Category.comp_id, Linear.comp_smul] at hh
  simp only [closeInside, crossed, imageDagger_id, imageDagger_invol, tensorMap,
    TensorData.PartialComposition.tensorHom_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc]
  exact hh

include ht hc hs in
theorem partialTranspose_id_adjoint :
    imageDagger partitionFunction traceFolds (symmetricLaws.partialTranspose x x v (𝟙 _)) =
      e • 𝟙 (symmetricLaws.prod X (symmetricLaws.dualObj v)) := by
  obtain ⟨p,hp⟩ := symmetricLaws.partialTranspose_surjective x x v (𝟙 _)
  have he := symmetricLaws.partialTranspose_product x x v x hc hs (𝟙 _) p
  rw [symmetricLaws.closeInside_id_left x x v ht p, symmetricLaws.partialTranspose_smul, hp,
    Category.comp_id] at he
  exact he.symm

include ht hc hs in
theorem partialTranspose_id (hr : star e = e) :
    symmetricLaws.partialTranspose x x v (𝟙 _) = e • 𝟙 (symmetricLaws.prod X (symmetricLaws.dualObj v)) := by
  rw [← imageDagger_invol partitionFunction traceFolds (symmetricLaws.partialTranspose x x v (𝟙 _)),
    symmetricLaws.partialTranspose_id_adjoint x v ht hc hs, imageDagger_smul, imageDagger_id, hr]

include ht hc hs in
theorem partialTranspose_pad (hr : star e = e) (f : X ⟶ Y) :
    symmetricLaws.partialTranspose x y v (symmetricLaws.tensorMap (𝟙 V) f) =
      e • symmetricLaws.tensorMap f (𝟙 (symmetricLaws.dualObj v)) := by
  have h := symmetricLaws.partialTranspose_pre y y v x f (𝟙 _)
  rw [Category.comp_id, symmetricLaws.partialTranspose_id y v ht hc hs hr, Linear.comp_smul,
    Category.comp_id] at h
  exact h


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
