module

public import Wormholes.PinCCylinderCoordinates
public import Wormholes.PinCCollarDuality

/-!
# Geometric fields for a change of collars sending t to −t

Reflect in the original strip and follow by a change from the source
with both labels reversed. The resulting map acts by the differential
of t ↦ −t followed by the spatial Jacobian. It preserves the
metric and the connection on the complex determinant line and reverses the time translations.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Collar

open CategoryTheory TimeDependentCoframes Wormholes.Spatial.Germ.Cylinder

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] normedE spaceE normedA spaceA topologyH topologyM charted

variable {X Y : Collar.{r,l,u,v,m,j,a} V L b}
  (unitVector : L) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)
  (p : X.conjugateDual ⟶ Y)

local notation "R" => reflect unitVector he hL X

def reverseTangent (i : X.Index) (k : Y.Index) (x : X.Base) : (ℝ × X.SpatialChart) →L[ℝ] (ℝ × Y.SpatialChart) :=
  (cylinderTangent p i k x).comp (timeFlip X.SpatialChart)

theorem reverseTangent_apply (i : X.Index) (k : Y.Index) (x : X.Base) (u : ℝ × X.SpatialChart) :
    reverseTangent p i k x u = cylinderTangent p i k x (timeFlip X.SpatialChart u) := rfl

theorem reverseFields_proj (x : X.Total) :
    (p.map (R x)).proj = (Tube.negateTime b x.proj.1,baseMap p x.proj.2) :=
  baseMap_total_proj p (R x)

theorem reverseFields_act (x : X.Total) (g : pinC V) :
    p.map (R (X.tube.act X.base X.hb x g)) = Y.tube.act Y.base Y.hb (p.map (R x)) g := by
  rw [reflect, X.tube.reflect_act]
  exact map_act p _ g

theorem reverseFields_deriv (i : X.Index) (k : Y.Index) (x : Times b × X.Base)
    (hx : x.2 ∈ X.cover i) (hy : baseMap p x.2 ∈ Y.cover k) :
    HasFDerivAt (fun z : ℝ × X.SpatialChart =>
      (-z.1,Y.tube.chart k (baseMap p ((X.tube.chart i).symm z.2))))
      (reverseTangent p i k x.2) (x.1.val,X.tube.chart i x.2) := by
  obtain ⟨d,_,_,_⟩ := baseMap_witness p
  exact hasFDerivAt_fst.neg.prodMk
    ((d.spatial i k x.2 hx hy).hasFDerivAt.comp (x.1.val,X.tube.chart i x.2) (f := Prod.snd)
      hasFDerivAt_snd)

theorem reverseFields_coordinates (i : X.Index) (k : Y.Index) (x : X.Total)
    (hx : x.proj.2 ∈ X.cover i) (hy : baseMap p x.proj.2 ∈ Y.cover k) (u : ℝ × X.SpatialChart) :
    Y.tube.coordinates Y.base Y.hb k (p.map (R x)) (reverseTangent p i k x.proj.2 u) =
      X.tube.coordinates X.base X.hb i x u := by
  obtain ⟨d,_,_,hd⟩ := baseMap_witness p
  rw [← hd]
  exact (d.onStrip_coordinates X.base X.hb Y.base Y.hb i k (R x) hx hy (timeFlip X.SpatialChart u)).trans
    (X.tube.reflect_coordinates X.base X.hb unitVector he hL X.unitDet X.unitNormal X.timeNormal i x hx u.1 u.2)

theorem reverseFields_metric (i : X.Index) (k : Y.Index) (x : Times b × X.Base)
    (hx : x.2 ∈ X.cover i) (hy : baseMap p x.2 ∈ Y.cover k) (u v : ℝ × X.SpatialChart) :
    (Y.tube.metric k).spacetimeMetric (-x.1.val) (baseMap p x.2)
      (reverseTangent p i k x.2 u) (reverseTangent p i k x.2 v) =
        (X.tube.metric i).spacetimeMetric x.1.val x.2 u v := by
  obtain ⟨d,_,_,_⟩ := baseMap_witness p
  let y := (Tube.negateTime b x.1,x.2)
  refine (d.metric i k y hx hy (timeFlip X.SpatialChart u) (timeFlip X.SpatialChart v)).trans ?_
  exact ((X.tube.metric i).at_zero hx y.1.property (timeFlip X.SpatialChart u) (timeFlip X.SpatialChart v)).trans
    (((X.tube.metric i).reflection x.2 hx u.1 v.1 u.2 v.2).trans
      ((X.tube.metric i).at_zero hx x.1.property u v).symm)

theorem reverseFields_path_deriv (i : X.Index) (k : Y.Index) (q : ℝ → X.Total) (s : ℝ)
    (hx : (q s).proj.2 ∈ X.cover i) (hy : baseMap p (q s).proj.2 ∈ Y.cover k)
    (hc : ContinuousAt (fun r => (q r).proj) s) (u : ℝ × X.SpatialChart)
    (hu : HasDerivAt (X.tube.basePath X.base X.hb i q) u s) :
    HasDerivAt (Y.tube.basePath Y.base Y.hb k (p.map ∘ R ∘ q))
      (reverseTangent p i k (q s).proj.2 u) s := by
  obtain ⟨d,_,_,hd⟩ := baseMap_witness p
  let y := fun r => (R (q r)).proj
  have hc' : ContinuousAt y s :=
    ((Tube.negateTime b).continuous.continuousAt.comp hc.fst).prodMk_nhds hc.snd
  have hu' : HasDerivAt (inChart (X.tube.chart i) ∘ y) (timeFlip X.SpatialChart u) s :=
    (timeFlip X.SpatialChart).hasFDerivAt.comp_hasDerivAt s hu
  rw [← hd]
  exact d.inChart_deriv i k y s (timeFlip X.SpatialChart u) hx hy hc' hu'

theorem reverseFields_horizontal (i : X.Index) (k : Y.Index) (q : ℝ → X.Total) (s : ℝ)
    (hx : (q s).proj.2 ∈ X.cover i) (hy : baseMap p (q s).proj.2 ∈ Y.cover k)
    (hc : ContinuousAt (fun r => (q r).proj) s)
    (hd : DifferentiableAt ℝ (X.tube.basePath X.base X.hb i q) s) :
    Y.tube.horizontal Y.base Y.hb k (p.map ∘ R ∘ q) s ↔
      X.tube.horizontal X.base X.hb i q s := by
  obtain ⟨d,_,_,heq⟩ := baseMap_witness p
  have hc' : ContinuousAt (fun r => (R (q r)).proj) s :=
    ((Tube.negateTime b).continuous.continuousAt.comp hc.fst).prodMk_nhds hc.snd
  have hd' : DifferentiableAt ℝ (X.tube.basePath X.base X.hb i (R ∘ q)) s :=
    hd.fst.neg.prodMk hd.snd
  rw [← heq]
  exact (d.onStrip_horizontal X.base X.hb Y.base Y.hb i k (R ∘ q) s hx hy hc' hd').trans
    (X.tube.reflect_horizontal X.base X.hb unitVector he hL X.unitDet X.unitNormal X.symmetry i q hx hc.snd hd)

theorem reverseFields_shift (s : ℝ) (x : X.Total)
    (hx : x ∈ (X.tube.shift X.base X.hb s).source) :
    p.map (R (X.tube.shift X.base X.hb s x)) =
      Y.tube.shift Y.base Y.hb (-s) (p.map (R x)) := by
  obtain ⟨d,_,_,hd⟩ := baseMap_witness p
  rw [← hd, reflect, X.tube.reflect_shift X.base X.hb unitVector he hL X.unitDet X.unitNormal s x hx]
  exact d.onStrip_shift X.base X.hb Y.base Y.hb (-s) (R x)
    ((X.tube.reflect_shift_source X.base X.hb unitVector he hL X.unitDet X.unitNormal s x).mpr hx)

end Wormholes.PinPlus.PinC.Collar
