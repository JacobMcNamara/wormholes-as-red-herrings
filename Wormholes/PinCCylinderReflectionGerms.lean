module

public import Wormholes.PinCCylinderReflection
public import Wormholes.PinCCylinderBoundaryMaps
public import Wormholes.PinCStripGermNatural

/-!
# The germs of the reflection at the two ends of a Pinᶜ cylinder

Reflection about t = s/2 maps an open neighborhood of the initial
slice to one of the final slice and conversely. Compute the maps
on the two germs using the cylinder coordinates.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Collar

open CategoryTheory Wormholes.Spatial.Germ
open Cylinder

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] normedE spaceE normedA spaceA topologyH topologyM charted

variable {X Y : Collar.{r,l,u,v,m,j,a} V L b}
  (unitVector : L) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)

/-- The germ of the reflection on the bundle with time-dependent coframes. -/
def zeroSliceReflection (X : Collar V L b) : Arrow X.zeroSlice X.zeroSlice :=
  X.tube.reflectGerm X.base X.hb unitVector he hL X.unitDet X.unitNormal

theorem zeroSliceReflection_reflect (X : Collar V L b) :
    zeroSliceReflection unitVector he hL X = X.tube.zeroSliceArrow X.base X.hb (reflect unitVector he hL X)
      (X.tube.reflect_zeroSlice X.base X.hb unitVector he hL X.unitDet X.unitNormal) := rfl

theorem zeroSliceReflection_zeroChart (X : Collar V L b) :
    (zeroSliceReflection unitVector he hL X).trans X.zeroChart = X.zeroChart.trans (rho unitVector he hL
      X).germ.top :=
  X.tube.reflectGerm_intertwine X.base X.hb unitVector he hL X.unitDet X.unitNormal

theorem endChart_cylinderReflection (p : X ⟶ Y) (s t : ℝ) :
    (endChart p s).trans (Cylinder.reflectionProd s t (rhoOnSliceBundle unitVector he hL Y)) =
      (zeroSliceReflection unitVector he hL X).trans (endChart p t) := by
  have h₀ : (zeroSliceReflection unitVector he hL X).trans X.zeroChart =
      X.zeroChart.trans (Cylinder.reflectionProd 0 0 (rhoOnSliceBundle unitVector he hL X)) := by
    rw [reflectionProd_zero]
    exact zeroSliceReflection_zeroChart unitVector he hL X
  have h : (restriction p).trans (rhoOnSliceBundle unitVector he hL Y) =
      (rhoOnSliceBundle unitVector he hL X).trans (restriction p) :=
    Homeomorph.ext fun x => (rhoOnSliceBundle_natural unitVector he hL p x).symm
  rw [endChart, endChart, Arrow.assoc, translationProd_trans_reflectionProd,
    ← Arrow.assoc (zeroSliceReflection unitVector he hL X), h₀, Arrow.assoc,
      reflectionProd_trans_translationProd, h]

/-- The same ambient homeomorphism is used at each end. -/
def reflectionAtStart (X : Collar V L b) (s : ℝ) :
    Map (level 0 X.SliceSpace) (level s X.SliceSpace) where
  partialHomeomorph := (cylinderReflection unitVector he hL X s).toOpenPartialHomeomorph
  source := Set.subset_univ _
  target := Set.subset_univ _
  maps z hz := (cylinderReflection_mem_end unitVector he hL X s z).mpr hz
  back z hz := (cylinderReflection_mem_end unitVector he hL X s ((cylinderReflection unitVector he hL X
    s).symm z)).mp
    (by rw [Homeomorph.apply_symm_apply]; exact hz)

def reflectionAtEnd (X : Collar V L b) (s : ℝ) :
    Map (level s X.SliceSpace) (level 0 X.SliceSpace) where
  partialHomeomorph := (cylinderReflection unitVector he hL X s).toOpenPartialHomeomorph
  source := Set.subset_univ _
  target := Set.subset_univ _
  maps z hz := (cylinderReflection_mem_start unitVector he hL X s z).mpr hz
  back z hz := (cylinderReflection_mem_start unitVector he hL X s ((cylinderReflection unitVector he hL X
    s).symm z)).mp
    (by rw [Homeomorph.apply_symm_apply]; exact hz)

theorem reflectionAtStart_germ (X : Collar V L b) (s : ℝ) :
    Arrow.mk (reflectionAtStart unitVector he hL X s) = Cylinder.reflectionProd 0 s (rhoOnSliceBundle
      unitVector he hL X) :=
  Arrow.mk_eq.mpr fun _ _ => Filter.EventuallyEq.rfl

theorem reflectionAtEnd_germ (X : Collar V L b) (s : ℝ) :
    Arrow.mk (reflectionAtEnd unitVector he hL X s) = Cylinder.reflectionProd s 0 (rhoOnSliceBundle unitVector
      he hL X) :=
  Arrow.mk_eq.mpr fun _ _ => Filter.Eventually.of_forall fun z =>
    (cylinderReflection_end_map unitVector he hL X s z).symm

variable (p : BoundaryIdentifications X Y) (s : ℝ)

local notation "rhoOnSliceBundle" => rhoOnSliceBundle unitVector he hL p.representative
local notation "ρ" => rho unitVector he hL p.representative
local notation "Q" => exchangeBoundaryIdentifications p

theorem cylinderReflection_exchangeEnds :
    (endChart p.incomingIso 0).trans (Cylinder.reflectionProd 0 s (rhoOnSliceBundle)) =
        (zeroSliceReflection unitVector he hL X).trans (endChart (Q).outgoingIso s) ∧
    (endChart p.outgoingIso s).trans (Cylinder.reflectionProd s 0 (rhoOnSliceBundle)) =
        (zeroSliceReflection unitVector he hL Y).trans (endChart (Q).incomingIso 0) :=
  ⟨endChart_cylinderReflection unitVector he hL p.incomingIso 0 s, endChart_cylinderReflection unitVector
    he hL p.outgoingIso s 0⟩

theorem cylinderReflection_exchangeEnds_ambient :
    (endChart p.incomingIso 0).trans (Arrow.mk (reflectionAtStart unitVector he hL p.representative s)) =
        (zeroSliceReflection unitVector he hL X).trans (endChart (Q).outgoingIso s) ∧
    (endChart p.outgoingIso s).trans (Arrow.mk (reflectionAtEnd unitVector he hL p.representative s)) =
        (zeroSliceReflection unitVector he hL Y).trans (endChart (Q).incomingIso 0) := by
  rw [reflectionAtStart_germ, reflectionAtEnd_germ]
  exact cylinderReflection_exchangeEnds unitVector he hL p s

theorem cylinderReflection_exchangeEnds_rho :
    (endChart p.incomingIso 0).trans ((ρ).germ.top.trans (translationProd 0 s (Homeomorph.refl
      p.representative.SliceSpace))) =
        (zeroSliceReflection unitVector he hL X).trans (endChart (Q).outgoingIso s) ∧
    (endChart p.outgoingIso s).trans ((translationProd s 0 (Homeomorph.refl p.representative.SliceSpace)).trans
      (ρ).germ.top) =
        (zeroSliceReflection unitVector he hL Y).trans (endChart (Q).incomingIso 0) := by
  rw [← cylinderReflection_start, ← cylinderReflection_end]
  exact cylinderReflection_exchangeEnds unitVector he hL p s

end Wormholes.PinPlus.PinC.Collar
