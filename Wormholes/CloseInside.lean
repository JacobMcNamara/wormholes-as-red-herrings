module

public import Wormholes.PadInside
public import Wormholes.TransportMove

/-!
# Compatibility of the partial trace and partial transpose

Inserting W is adjoint to tracing W. Partial transpose preserves pairings
and is onto. This gives compatibility for arbitrary maps without any
factorization assumption on the tested arrow.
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

def closeInside (p : symmetricLaws.prod V (symmetricLaws.prod W X) ⟶ symmetricLaws.prod V (symmetricLaws.prod
    W Y)) :
    symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y :=
  symmetricLaws.leftTrace (symmetricLaws.prodHSProjector v x) (symmetricLaws.prodHSProjector v y) w
    ((symmetricLaws.headSwap w v x).hom ≫ p ≫ (symmetricLaws.headSwap w v y).inv)

def closeOutside (p : symmetricLaws.prod (symmetricLaws.prod W X) (symmetricLaws.dualObj v) ⟶
    symmetricLaws.prod (symmetricLaws.prod W Y) (symmetricLaws.dualObj v)) :
    symmetricLaws.prod X (symmetricLaws.dualObj v) ⟶ symmetricLaws.prod Y (symmetricLaws.dualObj v) :=
  symmetricLaws.leftTrace (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v))
    (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector v)) w
    ((symmetricLaws.assocIso w x (symmetricLaws.dualHSProjector v)).inv ≫ p ≫ (symmetricLaws.assocIso w y
      (symmetricLaws.dualHSProjector v)).hom)

theorem padInside_pairing (p : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y)
    (q : symmetricLaws.prod V (symmetricLaws.prod W X) ⟶ symmetricLaws.prod V (symmetricLaws.prod W Y)) :
    inner ℂ ((symmetricLaws.prodHSProjector v (symmetricLaws.prodHSProjector w x)).outKet
      (symmetricLaws.padInside x y v w p))
        ((symmetricLaws.prodHSProjector v (symmetricLaws.prodHSProjector w x)).outKet q) =
      inner ℂ ((symmetricLaws.prodHSProjector v x).outKet p) ((symmetricLaws.prodHSProjector v x).outKet
        (symmetricLaws.closeInside x y v w q)) := by
  rw [padInside, closeInside, symmetricLaws.leftTrace_pairing]
  exact (symmetricLaws.prodHSProjector w (symmetricLaws.prodHSProjector v x)).outKet_transport_move cylinders
    (symmetricLaws.prodHSProjector v (symmetricLaws.prodHSProjector w x)) (symmetricLaws.prodHSProjector w
      (symmetricLaws.prodHSProjector v y))
    (symmetricLaws.headSwap w v x) (symmetricLaws.headSwap w v y) (symmetricLaws.headSwap_unitary w v x)
    (symmetricLaws.headSwap_unitary w v y) _ q

theorem partialTranspose_closeInside (hc : symmetricLaws.DualityTensorIdentity v w)
    (hs : symmetricLaws.SwapSquare v w)
    (q : symmetricLaws.prod V (symmetricLaws.prod W X) ⟶ symmetricLaws.prod V (symmetricLaws.prod W Y)) :
    symmetricLaws.partialTranspose x y v (symmetricLaws.closeInside x y v w q) =
      symmetricLaws.closeOutside x y v w (symmetricLaws.partialTranspose (symmetricLaws.prodHSProjector w x)
        (symmetricLaws.prodHSProjector w y) v q) := by
  apply (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)).outKet_inner_ext
  intro d
  obtain ⟨p,rfl⟩ := symmetricLaws.partialTranspose_surjective x y v d
  rw [symmetricLaws.partialTranspose_inner, ← symmetricLaws.padInside_pairing, ← symmetricLaws.partialTranspose_inner (symmetricLaws.prodHSProjector w x)
    (symmetricLaws.prodHSProjector w y) v, symmetricLaws.partialTranspose_padInside x y v w hc hs,
      closeOutside, symmetricLaws.leftTrace_pairing]
  let a := symmetricLaws.assocIso w x (symmetricLaws.dualHSProjector v)
  let b := symmetricLaws.assocIso w y (symmetricLaws.dualHSProjector v)
  have ha : a.symm.inv = imageDagger partitionFunction traceFolds a.symm.hom := by
    simp only [a, Iso.symm_inv, Iso.symm_hom, symmetricLaws.assocIso_unitary, imageDagger_invol]
  have hb : b.symm.inv = imageDagger partitionFunction traceFolds b.symm.hom := by
    simp only [b, Iso.symm_inv, Iso.symm_hom, symmetricLaws.assocIso_unitary, imageDagger_invol]
  exact (symmetricLaws.prodHSProjector w (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector
    v))).outKet_transport_move cylinders
    (symmetricLaws.prodHSProjector (symmetricLaws.prodHSProjector w x) (symmetricLaws.dualHSProjector v))
    (symmetricLaws.prodHSProjector w (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector v)))
      a.symm b.symm ha hb _ _


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
