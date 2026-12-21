module

public import Wormholes.BiPad
public import Wormholes.TransportMove

/-!
# Partial trace and partial transpose with distinct first factors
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

def biCloseInside (p : symmetricLaws.prod W (symmetricLaws.prod K X) ⟶ symmetricLaws.prod V
    (symmetricLaws.prod K Y)) :
    symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y :=
  symmetricLaws.leftTrace (symmetricLaws.prodHSProjector w x) (symmetricLaws.prodHSProjector v y) k
    ((symmetricLaws.headSwap k w x).hom ≫ p ≫ (symmetricLaws.headSwap k v y).inv)

def biCloseOutside (p : symmetricLaws.prod (symmetricLaws.prod K X) (symmetricLaws.dualObj v) ⟶
    symmetricLaws.prod (symmetricLaws.prod K Y) (symmetricLaws.dualObj w)) :
    symmetricLaws.prod X (symmetricLaws.dualObj v) ⟶ symmetricLaws.prod Y (symmetricLaws.dualObj w) :=
  symmetricLaws.leftTrace (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v))
    (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector w)) k
    ((symmetricLaws.assocIso k x (symmetricLaws.dualHSProjector v)).inv ≫ p ≫ (symmetricLaws.assocIso k y
      (symmetricLaws.dualHSProjector w)).hom)

theorem biPadInside_pairing (p : symmetricLaws.prod W X ⟶ symmetricLaws.prod V Y)
    (q : symmetricLaws.prod W (symmetricLaws.prod K X) ⟶ symmetricLaws.prod V (symmetricLaws.prod K Y)) :
    inner ℂ ((symmetricLaws.prodHSProjector w (symmetricLaws.prodHSProjector k x)).outKet
      (symmetricLaws.biPadInside x y v w k p))
        ((symmetricLaws.prodHSProjector w (symmetricLaws.prodHSProjector k x)).outKet q) =
      inner ℂ ((symmetricLaws.prodHSProjector w x).outKet p)
        ((symmetricLaws.prodHSProjector w x).outKet (symmetricLaws.biCloseInside x y v w k q)) := by
  rw [biPadInside, biCloseInside, symmetricLaws.leftTrace_pairing]
  exact (symmetricLaws.prodHSProjector k (symmetricLaws.prodHSProjector w x)).outKet_transport_move cylinders
    (symmetricLaws.prodHSProjector w (symmetricLaws.prodHSProjector k x)) (symmetricLaws.prodHSProjector k
      (symmetricLaws.prodHSProjector v y))
    (symmetricLaws.headSwap k w x) (symmetricLaws.headSwap k v y) (symmetricLaws.headSwap_unitary k w x)
    (symmetricLaws.headSwap_unitary k v y) _ q

theorem partialTransposeBetween_closeInside (hv : symmetricLaws.DualityTensorIdentity v k)
    (hw : symmetricLaws.DualityTensorIdentity w k)
    (hs : symmetricLaws.BiSwapSquare v w k)
    (q : symmetricLaws.prod W (symmetricLaws.prod K X) ⟶ symmetricLaws.prod V (symmetricLaws.prod K Y)) :
    symmetricLaws.partialTransposeBetween x y v w (symmetricLaws.biCloseInside x y v w k q) =
      symmetricLaws.biCloseOutside x y v w k (symmetricLaws.partialTransposeBetween
        (symmetricLaws.prodHSProjector k x) (symmetricLaws.prodHSProjector k y) v w q) := by
  apply (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)).outKet_inner_ext
  intro d
  obtain ⟨p,rfl⟩ := symmetricLaws.partialTransposeBetween_surjective x y v w d
  rw [symmetricLaws.partialTransposeBetween_inner, ← symmetricLaws.biPadInside_pairing, ← symmetricLaws.partialTransposeBetween_inner (symmetricLaws.prodHSProjector k x)
    (symmetricLaws.prodHSProjector k y) v w, symmetricLaws.partialTransposeBetween_padInside x y v w k hv hw hs,
    biCloseOutside, symmetricLaws.leftTrace_pairing]
  let a := symmetricLaws.assocIso k x (symmetricLaws.dualHSProjector v)
  let b := symmetricLaws.assocIso k y (symmetricLaws.dualHSProjector w)
  have ha : a.symm.inv = imageDagger partitionFunction traceFolds a.symm.hom := by
    simp only [a, Iso.symm_inv, Iso.symm_hom, symmetricLaws.assocIso_unitary, imageDagger_invol]
  have hb : b.symm.inv = imageDagger partitionFunction traceFolds b.symm.hom := by
    simp only [b, Iso.symm_inv, Iso.symm_hom, symmetricLaws.assocIso_unitary, imageDagger_invol]
  exact (symmetricLaws.prodHSProjector k (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector
    v))).outKet_transport_move cylinders
    (symmetricLaws.prodHSProjector (symmetricLaws.prodHSProjector k x) (symmetricLaws.dualHSProjector v))
    (symmetricLaws.prodHSProjector k (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector w)))
      a.symm b.symm ha hb _ _


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
