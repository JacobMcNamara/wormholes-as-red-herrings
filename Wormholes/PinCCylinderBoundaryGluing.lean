module

public import Wormholes.PinCCylinderRegion
public import Wormholes.PinCCylinderGluingIso

/-!
# Gluing at the prescribed source, before taking classes

The compatibility test is on the shared boundary Y. The pushout is
over the two boundary identifications, allowing independent charts, bases
and time-dependent coframes on both sides.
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


variable (p : BoundaryIdentifications X Y) (q : BoundaryIdentifications Y Z) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)

theorem endMap_center (f : X ⟶ Y) (s : ℝ) (x : X.SliceSpace) :
    (endMap f s).partialHomeomorph (X.center x) = (s, restriction f x) := by
  rw [endMap_apply, product_center]
  exact Prod.ext (add_zero _) rfl

theorem endChart_center (f : X ⟶ Y) (s : ℝ) (x : X.SliceSpace) :
    (endChart f s).onSlice ⟨X.center x, rfl⟩ = levelHomeomorph s _ (restriction f x) :=
  Subtype.ext (endMap_center f s x)

theorem seam_on_strip (s : ℝ) (x : Y.Total) :
    (translationProdMap s 0 (restriction (gluingIso p q))).partialHomeomorph ((endMap p.outgoingIso
      s).partialHomeomorph x) =
      (endMap q.incomingIso 0).partialHomeomorph x := by
  rw [translationProdMap_apply, endMap_apply, endMap_apply]
  exact Prod.ext (by simp) (gluingIso_restriction p q _)

theorem join_on_strip (s t : ℝ) (x : Z.Total) :
    (translationProdMap t (s+t) (restriction (gluingIso p q)).symm).partialHomeomorph ((endMap q.outgoingIso
      t).partialHomeomorph x) =
      (endMap (join p q).outgoingIso (s+t)).partialHomeomorph x := by
  rw [translationProdMap_apply, endMap_apply, endMap_apply]
  have h : restriction (join p q).outgoingIso =
      (restriction q.outgoingIso).trans (restriction (gluingIso p q)).symm := by
    rw [← restriction_inv, ← restriction_comp]
    rfl
  rw [h]
  exact Prod.ext (by simp) rfl

variable {T N : Type*} [TopologicalSpace T] [TopologicalSpace N]

theorem gluing_base_pushout
    (u : C(CylinderSpace s p.representative.Base,N)) (v : C(CylinderSpace t q.representative.Base,N))
    (h : ∀ y : Y.Base, u (cylinderEnd hs (baseMap p.outgoingIso y)) = v (cylinderStart ht
      (baseMap q.incomingIso y))) :
    ∃! w : C(CylinderSpace (s+t) (join p q).representative.Base,N), (∀ x, w (cylinderLeft s ht x) = u x) ∧
      (∀ z, w (cylinderRight hs t (baseMap (gluingIso p q)) z) = v z) := by
  refine cylinder_pushout hs ht (baseMap (gluingIso p q)) u v ?_
  intro x
  obtain ⟨y,rfl⟩ := (baseMap p.outgoingIso).surjective x
  rw [gluingIso_baseMap]
  exact h y

variable (u : C(CylinderSpace s p.representative.SliceSpace,T))
  (v : C(CylinderSpace t q.representative.SliceSpace,T))
  (h : ∀ y : Y.SliceSpace, u (cylinderEnd hs (restriction p.outgoingIso y)) =
    v (cylinderStart ht (restriction q.incomingIso y)))

include h in
theorem gluing_compatible (x : p.representative.SliceSpace) :
    u (cylinderEnd hs x) = v (cylinderStart ht (restriction (gluingIso p q) x)) := by
  obtain ⟨y,rfl⟩ := (restriction p.outgoingIso).surjective x
  rw [gluingIso_restriction]
  exact h y

include h in
theorem gluing_pushout :
    ∃! w : C(CylinderSpace (s+t) (join p q).representative.SliceSpace,T), (∀ x, w (cylinderLeft s ht x) = u x) ∧
      (∀ z, w (cylinderRight hs t (restriction (gluingIso p q)) z) = v z) :=
  cylinder_pushout hs ht _ u v (gluing_compatible p q hs ht u v h)

include h in
theorem gluing_bundle_pushout
    (π : T → N) (u₀ : C(CylinderSpace s p.representative.Base,N))
      (v₀ : C(CylinderSpace t q.representative.Base,N))
    (ρ : T → pinC V → T)
    (hu : ∀ x, π (u x) = u₀ (p.representative.cylinderProj s x))
    (hv : ∀ z, π (v z) = v₀ (q.representative.cylinderProj t z))
    (hu' : ∀ x g, u (p.representative.cylinderAct s x g) = ρ (u x) g)
    (hv' : ∀ z g, v (q.representative.cylinderAct t z g) = ρ (v z) g) :
    ∃! w : C(CylinderSpace (s+t) (join p q).representative.SliceSpace,T),
      (∀ x, w (cylinderLeft s ht x) = u x) ∧
      (∀ z, w (cylinderRight hs t (restriction (gluingIso p q)) z) = v z) ∧
      (∀ x g, w ((join p q).representative.cylinderAct (s+t) x g) = ρ (w x) g) ∧
      ∃! w₀ : C(CylinderSpace (s+t) (join p q).representative.Base,N),
        (∀ x, w₀ (cylinderLeft s ht x) = u₀ x) ∧
        (∀ z, w₀ (cylinderRight hs t (baseMap (gluingIso p q)) z) = v₀ z) ∧
        (∀ x, π (w x) = w₀ ((join p q).representative.cylinderProj (s+t) x)) := by
  have hh := gluing_compatible p q hs ht u v h
  obtain ⟨w,⟨hl,hr,he,hπ⟩,_⟩ :=
    cylinder_bundle_pushout (gluingIso p q) hs ht u v hh π u₀ v₀ ρ hu hv hu' hv'
  refine ⟨w, ⟨hl,hr,he, ?_⟩, ?_⟩
  · have h₀ := cylinderGlue_base_seam (gluingIso p q) hs ht u v hh π u₀ v₀ hu hv
    refine ⟨cylinderGlue hs ht _ u₀ v₀ h₀,
      ⟨cylinderGlue_left hs ht _ u₀ v₀ h₀, cylinderGlue_right hs ht _ u₀ v₀ h₀,hπ⟩,?_⟩
    intro w' hw'
    exact (cylinder_pushout hs ht _ u₀ v₀ h₀).unique ⟨hw'.1,hw'.2.1⟩
      ⟨cylinderGlue_left hs ht _ u₀ v₀ h₀, cylinderGlue_right hs ht _ u₀ v₀ h₀⟩
  · intro w' hw'
    exact (gluing_pushout p q hs ht u v h).unique ⟨hw'.1,hw'.2.1⟩ ⟨hl,hr⟩

end Wormholes.PinPlus.PinC.Collar
