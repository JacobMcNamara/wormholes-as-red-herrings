module

public import Wormholes.PartialTrace
public import Wormholes.RestrictedNaturality

/-!
# Iterated left traces

The defining pairing for a left trace converts a trace over two leading
objects into two successive traces. For the empty object this pairing
identifies the trace with transport by the left unitors.
-/

@[expose] public noncomputable section
open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V W : ProjectorImage bordisms partitionFunction traceFolds}
  (x : X.HSProjector) (y : Y.HSProjector) (v : V.HSProjector) (w : W.HSProjector)

/-- Closing a product amounts to closing its first factor and then its second. -/
theorem leftTrace_prod (p : symmetricLaws.prod (symmetricLaws.prod V W) X ⟶ symmetricLaws.prod
    (symmetricLaws.prod V W) Y) :
    symmetricLaws.leftTrace x y (symmetricLaws.prodHSProjector v w) p =
      symmetricLaws.leftTrace x y w (symmetricLaws.leftTrace (symmetricLaws.prodHSProjector w x)
        (symmetricLaws.prodHSProjector w y) v
        ((symmetricLaws.assocIso v w x).inv ≫ p ≫ (symmetricLaws.assocIso v w y).hom)) := by
  apply x.outKet_inner_ext
  intro f
  rw [symmetricLaws.leftTrace_pairing, symmetricLaws.leftTrace_pairing, symmetricLaws.leftTrace_pairing]
  have hn : symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod V W)) f ≫ (symmetricLaws.assocIso v w y).hom =
      (symmetricLaws.assocIso v w x).hom ≫ symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.tensorMap (𝟙 W) f) := by
    have h := symmetricLaws.assocIso_natural v w x v w y (𝟙 V) (𝟙 W) f
    rw [TensorData.PartialComposition.tensorHom_id] at h
    exact h
  have he := (symmetricLaws.prodHSProjector (symmetricLaws.prodHSProjector v w) x).outKet_inner_transport
    cylinders
    (symmetricLaws.prodHSProjector v (symmetricLaws.prodHSProjector w x)) (symmetricLaws.prodHSProjector
      (symmetricLaws.prodHSProjector v w) y)
    (symmetricLaws.assocIso v w x) (symmetricLaws.assocIso v w y) (symmetricLaws.assocIso_unitary v w x)
    (symmetricLaws.assocIso_unitary v w y) (symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod V W)) f) p
  rw [hn, Iso.inv_hom_id_assoc] at he
  exact he.symm

/-- Closing the empty object cancels the left unitor at both ends. -/
theorem leftTrace_empty (unitorLaws : boundaryOps.UnitorLaws)
    (p : symmetricLaws.prod (identityProjector partitionFunction traceFolds spatial.empty) X ⟶
      symmetricLaws.prod (identityProjector partitionFunction traceFolds spatial.empty) Y) :
    symmetricLaws.leftTrace x y (ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial) p =
      (symmetricLaws.unitLIso x unitorLaws).hom ≫ p ≫ (symmetricLaws.unitLIso y unitorLaws).inv := by
  apply x.outKet_inner_ext
  intro f
  rw [symmetricLaws.leftTrace_pairing]
  have he := x.outKet_inner_transport cylinders (symmetricLaws.prodHSProjector (ProjectorImage.emptyHSProjector
    partitionFunction traceFolds spatial) x)
    y (symmetricLaws.unitLIso x unitorLaws) (symmetricLaws.unitLIso y unitorLaws)
      (symmetricLaws.unitLIso_unitary x unitorLaws) (symmetricLaws.unitLIso_unitary y unitorLaws)
    f ((symmetricLaws.unitLIso x unitorLaws).hom ≫ p ≫ (symmetricLaws.unitLIso y unitorLaws).inv)
  rw [symmetricLaws.unitLIso_natural unitorLaws x y] at he
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using he

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
