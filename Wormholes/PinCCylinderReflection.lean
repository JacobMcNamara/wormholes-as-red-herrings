module

public import Wormholes.PinCCollarHermitianStructure
public import Wormholes.GermCylinderEnd
public import Wormholes.GermCylinderRegion

/-!
# The Hermitian structure on a Pinᶜ cylinder

On the product with the total space of the bundle over the initial
slice, reflect t to s−t and apply the lift defining ρ_B. This
homeomorphism interchanges the ends of [0,s] × B. Its inverse
uses ρ_{B̄^∨}. Using ρ_{B̄} instead gives the central deck
transformation in the composite, as in the Pin⁺ convention.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Collar

open CategoryTheory Wormholes.Spatial.Germ

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] normedE spaceE normedA spaceA topologyH topologyM charted

variable {X Y : Collar.{r,l,u,v,m,j,a} V L b}
  (unitVector : L) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)

def rhoOnSliceBundle (X : Collar V L b) : X.SliceSpace ≃ₜ X.SliceSpace :=
  bundleRho X.tube.fixed.slice X.tube.isOpen X.base X.hb X.tube.fixed.sliceContinuous
    unitVector he hL X.unitDet X.unitNormal

theorem rhoOnSliceBundle_natural (p : X ⟶ Y) (x : X.SliceSpace) :
    restriction p (rhoOnSliceBundle unitVector he hL X x) = rhoOnSliceBundle unitVector he hL Y
      (restriction p x) := by
  have h : (inducedCoverMap unitVector p).germ.top.trans (Cylinder.reflected (rhoOnSliceBundle unitVector
    he hL Y)) =
      (Cylinder.reflected (rhoOnSliceBundle unitVector he hL X)).trans (inducedCoverMap unitVector p).germ.top :=
    congrArg (fun q : coverWithNormal unitVector X ⟶ (coverWithNormal unitVector Y).conjugate.reversed =>
      q.germ.top)
      (rho_natural unitVector he hL p)
  rw [inducedCoverMap_top] at h
  exact congrArg (fun q : Arrow (Cylinder.zero X.SliceSpace) (Cylinder.zero Y.SliceSpace) =>
    (q.onSlice (Cylinder.zeroHomeomorph _ x)).val.2) h.symm

/-- Exchange the endpoints by the reflection about the middle time. -/
def cylinderReflection (X : Collar V L b) (s : ℝ) : (ℝ × X.SliceSpace) ≃ₜ (ℝ × X.SliceSpace) :=
  Cylinder.reflectionProdHomeomorph 0 s (rhoOnSliceBundle unitVector he hL X)

theorem cylinderReflection_natural (p : X ⟶ Y) (s : ℝ) (z : ℝ × X.SliceSpace) :
    Prod.map id (restriction p) (cylinderReflection unitVector he hL X s z) =
      cylinderReflection unitVector he hL Y s (Prod.map id (restriction p) z) :=
  Prod.ext rfl (rhoOnSliceBundle_natural unitVector he hL p z.2)

variable (X : Collar.{r,l,u,v,m,j,a} V L b) (s : ℝ)

local notation "rhoOnSliceBundle" => rhoOnSliceBundle unitVector he hL X
local notation "R" => cylinderReflection unitVector he hL X s

theorem rhoOnSliceBundle_rho : Cylinder.reflected (rhoOnSliceBundle) = (rho unitVector he hL X).germ.top := rfl

theorem cylinderReflection_apply (z : ℝ × X.SliceSpace) : R z = (s - z.1, rhoOnSliceBundle z.2) :=
  Prod.ext (congrArg (s - ·) (sub_zero z.1)) rfl

theorem cylinderReflection_mem_region (z : ℝ × X.SliceSpace) :
    R z ∈ Cylinder.region s X.SliceSpace ↔ z ∈ Cylinder.region s X.SliceSpace := by
  rw [cylinderReflection_apply]
  change 0 ≤ s - z.1 ∧ s - z.1 ≤ s ↔ 0 ≤ z.1 ∧ z.1 ≤ s
  rw [sub_nonneg, sub_le_self_iff, and_comm]

def cylinderRegionReflection : Cylinder.region s X.SliceSpace ≃ₜ Cylinder.region s X.SliceSpace :=
  (R).subtype (fun z => (cylinderReflection_mem_region unitVector he hL X s z).symm)

theorem cylinderRegionReflection_apply (z : Cylinder.region s X.SliceSpace) :
    (cylinderRegionReflection unitVector he hL X s z).val = (s - z.val.1, rhoOnSliceBundle z.val.2) :=
  cylinderReflection_apply unitVector he hL X s z.val

theorem cylinderReflection_mem_start (z : ℝ × X.SliceSpace) :
    R z ∈ Cylinder.level 0 X.SliceSpace ↔ z ∈ Cylinder.level s X.SliceSpace := by
  rw [cylinderReflection_apply]
  exact (sub_eq_zero.trans eq_comm)

theorem cylinderReflection_mem_end (z : ℝ × X.SliceSpace) :
    R z ∈ Cylinder.level s X.SliceSpace ↔ z ∈ Cylinder.level 0 X.SliceSpace := by
  rw [cylinderReflection_apply]
  exact sub_eq_self

/-- This representative of the first germ is the ambient mirror everywhere. -/
theorem cylinderReflection_start_map (z : ℝ × X.SliceSpace) :
    (Cylinder.reflectionProdMap 0 s (rhoOnSliceBundle)).partialHomeomorph z = R z := rfl

/-- Changing the origin to the other end gives the same ambient map. -/
theorem cylinderReflection_end_map (z : ℝ × X.SliceSpace) :
    (Cylinder.reflectionProdMap s 0 (rhoOnSliceBundle)).partialHomeomorph z = R z := by
  rw [Cylinder.reflectionProdMap_apply, cylinderReflection_apply]
  exact Prod.ext (show 0 - (z.1 - s) = s - z.1 by ring) rfl

theorem cylinderReflection_start :
    Cylinder.reflectionProd 0 s (rhoOnSliceBundle) = (rho unitVector he hL X).germ.top.trans
      (Cylinder.translationProd 0 s (Homeomorph.refl X.SliceSpace)) := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Filter.Eventually.of_forall fun z => Prod.ext
    (show s - (z.1 - 0) = s + (-z.1 - 0) by ring) rfl

theorem cylinderReflection_end :
    Cylinder.reflectionProd s 0 (rhoOnSliceBundle) = (Cylinder.translationProd s 0 (Homeomorph.refl X.SliceSpace)).trans
      (rho unitVector he hL X).germ.top := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Filter.Eventually.of_forall fun z => Prod.ext
    (show 0 - (z.1 - s) = -(0 + (z.1 - s)) by ring) rfl

def rhoOnConjugateDualSliceBundle : X.SliceSpace ≃ₜ X.SliceSpace :=
  bundleRho X.tube.fixed.slice X.tube.isOpen X.base X.hb X.tube.fixed.sliceContinuous
    unitVector he hL X.unitDet.opposite X.unitNormal.opposite

def rhoOnConjugateSliceBundle : X.SliceSpace ≃ₜ X.SliceSpace :=
  bundleRho X.tube.fixed.slice X.tube.isOpen X.base X.hb X.tube.fixed.sliceContinuous
    unitVector he hL X.unitDet.opposite X.unitNormal

theorem rhoOnConjugateDualSliceBundle_eq : rhoOnConjugateDualSliceBundle unitVector he hL X = rhoOnSliceBundle :=
  Homeomorph.ext (bundleRho_both X.tube.fixed.slice X.tube.isOpen X.base X.hb
    X.tube.fixed.sliceContinuous unitVector he hL X.unitDet X.unitNormal)

def conjugateDualCylinderReflection : (ℝ × X.SliceSpace) ≃ₜ (ℝ × X.SliceSpace) :=
  Cylinder.reflectionProdHomeomorph 0 s (rhoOnConjugateDualSliceBundle unitVector he hL X)

def conjugateCylinderReflection : (ℝ × X.SliceSpace) ≃ₜ (ℝ × X.SliceSpace) :=
  Cylinder.reflectionProdHomeomorph 0 s (rhoOnConjugateSliceBundle unitVector he hL X)

theorem cylinderReflection_doubleRho_eq_id (z : ℝ × X.SliceSpace) : conjugateDualCylinderReflection unitVector
    he hL X s (R z) = z :=
  Prod.ext (show s - (s - (z.1 - 0) - 0) = z.1 by ring)
    (bundleRho_both_eq_id X.tube.fixed.slice X.tube.isOpen X.base X.hb
      X.tube.fixed.sliceContinuous unitVector he hL X.unitDet X.unitNormal z.2)

theorem cylinderReflection_symm : (R).symm = conjugateDualCylinderReflection unitVector he hL X s := by
  apply Homeomorph.ext
  intro z
  obtain ⟨w, rfl⟩ := (R).surjective z
  rw [Homeomorph.symm_apply_apply, cylinderReflection_doubleRho_eq_id]

theorem conjugateDualCylinderReflection_eq : conjugateDualCylinderReflection unitVector he hL X s = R := by
  rw [conjugateDualCylinderReflection, rhoOnConjugateDualSliceBundle_eq, cylinderReflection]

theorem cylinderReflection_inverseDualCompRho_eq_deck (z : ℝ × X.SliceSpace) :
    conjugateCylinderReflection unitVector he hL X s (R z) = (z.1, bundleDeck X.tube.fixed.slice X.tube.isOpen
      X.base X.hb
      X.tube.fixed.sliceContinuous z.2) :=
  Prod.ext (show s - (s - (z.1 - 0) - 0) = z.1 by ring)
    (bundleRho_conjugate_eq_deck X.tube.fixed.slice X.tube.isOpen X.base X.hb
      X.tube.fixed.sliceContinuous unitVector he hL X.unitDet X.unitNormal z.2)

end Wormholes.PinPlus.PinC.Collar
