module

public import Wormholes.PinCCollarBase
public import Wormholes.GermCylinderEnd
public import Wormholes.GermCylinderBoundaryIdentifications

/-!
# The boundary identification induced by a time chart

Use the normalized gauge only to compute. The domain of each end
chart is the germ of the original strip. Both ends keep the positive
time direction. The outgoing boundary is changed by the inverse germ.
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


abbrev zeroSlice (X : Collar V L b) : Set X.Total := X.tube.zeroSlice X.base X.hb

def zeroChart (X : Collar V L b) : Arrow X.zeroSlice (level 0 X.SliceSpace) :=
  X.tube.germ X.base X.hb

def changeAtZeroSlice (p : X ⟶ Y) : Map X.zeroSlice Y.zeroSlice where
  partialHomeomorph := p.map.toOpenPartialHomeomorph
  source := Set.subset_univ _
  target := Set.subset_univ _
  maps x hx := by
    change (p.map x).proj.1.val = 0
    rw [baseMap_total_proj]
    exact hx
  back y hy := by
    change ((Groupoid.inv p).map y).proj.1.val = 0
    rw [baseMap_total_proj]
    exact hy

def zeroSliceGerm (p : X ⟶ Y) : Arrow X.zeroSlice Y.zeroSlice := Arrow.mk (changeAtZeroSlice p)

theorem zeroSliceGerm_strip (p : X ⟶ Y) {f : X.Base → Y.Base} (d : StripMap X.tube Y.tube le_rfl f)
    (hf : IsHomeomorph f) (hd : d.onStrip X.base X.hb Y.base Y.hb = ⇑p.map) :
    zeroSliceGerm p = d.germ X.base X.hb Y.base Y.hb hf := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall fun x => (congrFun hd x).symm.trans
    (d.germMap_apply X.base X.hb Y.base Y.hb hf x).symm

theorem zeroSliceGerm_inv (p : X ⟶ Y) : zeroSliceGerm (inv p) = (zeroSliceGerm p).symm := by
  rw [← Groupoid.inv_eq_inv]
  apply Arrow.mk_eq.mpr
  exact fun _ _ => Eventually.of_forall fun _ => rfl

theorem restriction_comp (p : X ⟶ Y) (q : Y ⟶ Z) :
    restriction (p ≫ q) = (restriction p).trans (restriction q) :=
  Homeomorph.ext (onZero_comp p q)

theorem restriction_id (X : Collar.{r,l,u,v,m,j,a} V L b) :
    restriction (𝟙 X) = Homeomorph.refl X.SliceSpace :=
  Homeomorph.ext fun x => onZero_id x

theorem restriction_inv (p : X ⟶ Y) : restriction (inv p) = (restriction p).symm := by
  rw [← Groupoid.inv_eq_inv]
  exact Homeomorph.ext fun _ => rfl

theorem restriction_injective : Function.Injective (restriction (X := X) (Y := Y)) :=
  fun _ _ h => onZero_ext (fun x => congrArg (fun f : X.SliceSpace ≃ₜ Y.SliceSpace => f x) h)

theorem zeroSliceGerm_zeroChart (p : X ⟶ Y) :
    (zeroSliceGerm p).trans Y.zeroChart = X.zeroChart.trans (translationProd 0 0 (restriction p)) := by
  obtain ⟨f,d,hf,_,_,hd⟩ := p.valid
  rw [zeroSliceGerm_strip p d hf hd, restriction_eq p d hf hd, translationProd_zero]
  exact d.germ_vertical X.base X.hb Y.base Y.hb hf

/-- Use p to identify the bundle near the spatial slice with the
germ at parameter s of the product cylinder for Y. -/
def endChart (p : X ⟶ Y) (s : ℝ) : Arrow X.zeroSlice (level s Y.SliceSpace) :=
  X.zeroChart.trans (translationProd 0 s (restriction p))

theorem endChart_zero (p : X ⟶ Y) : endChart p 0 = (zeroSliceGerm p).trans Y.zeroChart :=
  (zeroSliceGerm_zeroChart p).symm

theorem endChart_injective (s : ℝ) :
    Function.Injective (fun p : X ⟶ Y => endChart p s) := by
  intro p q h
  have h' := congrArg (Arrow.trans X.zeroChart.symm) h
  simp only [endChart, ← Arrow.assoc, Arrow.symm_trans_self, Arrow.refl_trans] at h'
  exact restriction_injective (translationProd_injective 0 s h')

theorem endChart_translationProd (p : X ⟶ Y) (q : Y ⟶ Z) (s t : ℝ) :
    (endChart p s).trans (translationProd s t (restriction q)) = endChart (p ≫ q) t := by
  rw [endChart, Arrow.assoc, translationProd_trans_translationProd, endChart, restriction_comp]

theorem endChart_comp (p : X ⟶ Y) (q : Y ⟶ Z) (s : ℝ) :
    endChart (p ≫ q) s = (zeroSliceGerm p).trans (endChart q s) := by
  rw [← endChart_translationProd p q 0 s, endChart_zero, Arrow.assoc]
  rfl

theorem endChart_post (p : BoundaryIdentifications X Y) (v : Y ⟶ Z) (s : ℝ) :
    endChart (change (𝟙 X) v p).outgoingIso s = (zeroSliceGerm v).symm.trans (endChart p.outgoingIso s) := by
  change endChart (inv v ≫ p.outgoingIso) s = _
  rw [endChart_comp, zeroSliceGerm_inv]

theorem cylinder_matches (p q : BoundaryIdentifications X Y) (s : ℝ) :
    p.Matches q ↔ ∃ f : p.representative ⟶ q.representative,
      (endChart p.incomingIso 0).trans (translationProd 0 0 (restriction f)) = endChart q.incomingIso 0 ∧
      (endChart p.outgoingIso s).trans (translationProd s s (restriction f)) = endChart q.outgoingIso s := by
  refine exists_congr fun f => ?_
  rw [endChart_translationProd, endChart_translationProd, (endChart_injective 0).eq_iff,
    (endChart_injective s).eq_iff]
  rfl

end Wormholes.PinPlus.PinC.Collar
