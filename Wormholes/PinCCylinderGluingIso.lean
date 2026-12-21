module

public import Wormholes.PinCCylinderBoundaryMaps
public import Wormholes.PinCCylinderPushout
public import Wormholes.GermCylinderRegion
public import Wormholes.GermProductCylinder

/-!
# The transition at the common boundary germ

The common boundary determines the entire change used on the overlap.
The two pieces agree as ambient germs along the common slice.
Their maps on the closed regions use exactly these coordinate changes.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Collar

open Filter
open scoped Topology

open CategoryTheory Wormholes.Spatial.Germ
open TimeDependentCoframes

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] normedE spaceE normedA spaceA topologyH topologyM charted

variable {X Y Z W : Collar.{r,l,u,v,m,j,a} V L b}

open Cylinder BordismRep


variable (p : BoundaryIdentifications X Y) (q : BoundaryIdentifications Y Z)

theorem endChart_gluingIso (s : ℝ) :
    (endChart p.outgoingIso s).trans (translationProd s 0 (restriction (gluingIso p q))) =
      endChart q.incomingIso 0 := by
  rw [endChart_translationProd, gluingIso_eq]

/-- Uniqueness as an ambient germ, allowing arbitrary partial
homeomorphisms compatible with the two prescribed charts. -/
theorem gluingIso_germ_unique (s : ℝ)
    (g : Arrow (level s p.representative.SliceSpace) (level 0 q.representative.SliceSpace))
    (hg : (endChart p.outgoingIso s).trans g = endChart q.incomingIso 0) :
    g = translationProd s 0 (restriction (gluingIso p q)) := by
  have h := congrArg (Arrow.trans (endChart p.outgoingIso s).symm)
    (hg.trans (endChart_gluingIso p q s).symm)
  simpa only [← Arrow.assoc, Arrow.symm_trans_self, Arrow.refl_trans] using h

theorem gluingIso_germ_exact (s : ℝ) :
    (endChart p.outgoingIso s).symm.trans (endChart q.incomingIso 0) = translationProd s 0 (restriction
      (gluingIso p q)) := by
  apply gluingIso_germ_unique
  rw [← Arrow.assoc, Arrow.self_trans_symm, Arrow.refl_trans]

theorem gluingIso_back (s : ℝ) :
    (endChart q.incomingIso 0).trans (translationProd 0 s (restriction (gluingIso p q)).symm) =
      endChart p.outgoingIso s := by
  rw [← translationProd_symm, ← endChart_gluingIso p q s, Arrow.assoc,
    Arrow.self_trans_symm, Arrow.trans_refl]

theorem join_incoming_chart :
    endChart (join p q).incomingIso 0 = endChart p.incomingIso 0 := rfl

theorem join_outgoing_chart (s t : ℝ) :
    endChart (join p q).outgoingIso (s+t) =
      (endChart q.outgoingIso t).trans (translationProd t (s+t) (restriction (gluingIso p q)).symm) := by
  change endChart (q.outgoingIso ≫ inv (gluingIso p q)) (s+t) = _
  rw [← restriction_inv, endChart_translationProd]

/-- The right inclusion is the restriction of a single ambient
homeomorphism. Its two endpoint germs are exactly the ones used above. -/
theorem right_inclusion_translationProd {s : ℝ} (hs : 0 < s) (t a : ℝ)
    (x : CylinderSpace t q.representative.SliceSpace) :
    (regionHomeomorph (s+t) p.representative.SliceSpace (cylinderRight hs t (restriction (gluingIso p q))
      x)).val =
      (translationProdMap a (s+a) (restriction (gluingIso p q)).symm).partialHomeomorph
        (regionHomeomorph t q.representative.SliceSpace x).val := by
  rw [translationProdMap_apply]
  exact Prod.ext (show s + x.1.val = s + a + (x.1.val - a) by ring) rfl

theorem left_inclusion_translationProd (s : ℝ) {t : ℝ} (ht : 0 < t) (a : ℝ)
    (x : CylinderSpace s p.representative.SliceSpace) :
    (regionHomeomorph (s+t) p.representative.SliceSpace (cylinderLeft s ht x)).val =
      (translationProdMap a a (Homeomorph.refl p.representative.SliceSpace)).partialHomeomorph
        (regionHomeomorph s p.representative.SliceSpace x).val := by
  rw [translationProdMap_apply]
  exact Prod.ext (show x.1.val = a + (x.1.val - a) by ring) rfl

theorem gluingIso_restriction (y : Y.SliceSpace) :
    restriction (gluingIso p q) (restriction p.outgoingIso y) = restriction q.incomingIso y := by
  rw [← Homeomorph.trans_apply, ← restriction_comp, gluingIso_eq]

theorem gluingIso_baseMap (y : Y.Base) :
    baseMap (gluingIso p q) (baseMap p.outgoingIso y) = baseMap q.incomingIso y := by
  rw [← Homeomorph.trans_apply, ← baseMap_comp, gluingIso_eq]

variable {s t : ℝ} (hs : 0 < s) (ht : 0 < t)

theorem gluingIso_bundle_points (y : Y.SliceSpace) :
    cylinderLeft s ht (cylinderEnd hs (restriction p.outgoingIso y)) =
      cylinderRight hs t (restriction (gluingIso p q)) (cylinderStart ht (restriction q.incomingIso y)) := by
  rw [← gluingIso_restriction p q]
  exact cylinder_commonBoundary hs ht _ _

theorem gluingIso_base_points (y : Y.Base) :
    cylinderLeft s ht (cylinderEnd hs (baseMap p.outgoingIso y)) =
      cylinderRight hs t (baseMap (gluingIso p q)) (cylinderStart ht (baseMap q.incomingIso y)) := by
  rw [← gluingIso_baseMap p q]
  exact cylinder_commonBoundary hs ht _ _

theorem join_outgoing_points (z : Z.SliceSpace) :
    cylinderRight hs t (restriction (gluingIso p q)) (cylinderEnd ht (restriction q.outgoingIso z)) =
      cylinderEnd (add_pos hs ht) (restriction (join p q).outgoingIso z) := by
  change _ = cylinderEnd _ (restriction (q.outgoingIso ≫ inv (gluingIso p q)) z)
  rw [restriction_comp, restriction_inv]
  rfl

theorem gluingIso_bundle_exact (x : CylinderSpace s p.representative.SliceSpace)
    (z : CylinderSpace t q.representative.SliceSpace) :
    cylinderLeft s ht x = cylinderRight hs t (restriction (gluingIso p q)) z ↔
      ∃ y : Y.SliceSpace, x = cylinderEnd hs (restriction p.outgoingIso y) ∧
        z = cylinderStart ht (restriction q.incomingIso y) := by
  rw [cylinder_commonBoundary_iff]
  constructor
  · rintro ⟨x,rfl,rfl⟩
    obtain ⟨y,rfl⟩ := (restriction p.outgoingIso).surjective x
    exact ⟨y,rfl,congrArg (cylinderStart ht) (gluingIso_restriction p q y)⟩
  · rintro ⟨y,rfl,rfl⟩
    exact ⟨_,rfl,congrArg (cylinderStart ht) (gluingIso_restriction p q y).symm⟩

theorem gluingIso_base_exact (x : CylinderSpace s p.representative.Base)
    (z : CylinderSpace t q.representative.Base) :
    cylinderLeft s ht x = cylinderRight hs t (baseMap (gluingIso p q)) z ↔
      ∃ y : Y.Base, x = cylinderEnd hs (baseMap p.outgoingIso y) ∧ z = cylinderStart ht (baseMap q.incomingIso
        y) := by
  rw [cylinder_commonBoundary_iff]
  constructor
  · rintro ⟨x,rfl,rfl⟩
    obtain ⟨y,rfl⟩ := (baseMap p.outgoingIso).surjective x
    exact ⟨y,rfl,congrArg (cylinderStart ht) (gluingIso_baseMap p q y)⟩
  · rintro ⟨y,rfl,rfl⟩
    exact ⟨_,rfl,congrArg (cylinderStart ht) (gluingIso_baseMap p q y).symm⟩

end Wormholes.PinPlus.PinC.Collar
