module

public import Wormholes.PinCCylinderRegion
public import Wormholes.PinCCylinderReflection

/-!
# Tangent coordinates and metric of the complete cylinder

Transport to the central slice keeps all tangent coordinates and the
static metric. Their pullbacks from that slice extend along the entire
real time axis. Spatial changes, translations and the mirror have the
specified differentials, including in the original time-dependent end charts.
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

def cylinderCoordinates (X : Collar V L b) (i : X.Index) (z : ℝ × X.SliceSpace)
    (u : ℝ × X.SpatialChart) : V :=
  X.tube.coordinates X.base X.hb i (X.center z.2) u

def cylinderMetric (X : Collar V L b) (i : X.Index) (z : ℝ × X.Base) :
    (ℝ × X.SpatialChart) →L[ℝ] (ℝ × X.SpatialChart) →L[ℝ] ℝ :=
  (X.tube.metric i).spacetimeMetric 0 z.2

variable (X)

theorem cylinder_inner (i : X.Index) (z : ℝ × X.SliceSpace) (hz : z.2.proj ∈ X.cover i)
    (u v : ℝ × X.SpatialChart) :
    inner ℝ (X.cylinderCoordinates i z u) (X.cylinderCoordinates i z v) =
      X.cylinderMetric i (z.1,z.2.proj) u v := by
  rw [cylinderCoordinates, cylinderCoordinates, coordinates, coordinates,
    LinearIsometryEquiv.inner_map_map]
  exact X.tube.isometry i (zeroTime X.tube.width,z.2.proj) hz u v

theorem product_coordinates (i : X.Index) (x : X.Total) (hx : x.proj.2 ∈ X.cover i) (u : ℝ × X.SpatialChart) :
    X.tube.coordinates X.base X.hb i (X.center (X.product x).2) u =
      X.tube.coordinates X.base X.hb i x u := by
  have he : X.tube.shift X.base X.hb (-x.proj.1.val) x = X.center (X.product x).2 := by
    apply X.product.injective
    rw [product_center, product, X.tube.product_shift, add_neg_cancel]
    exact Prod.ext (realTime_val X.tube.width (zeroTime X.tube.width)) rfl
  rw [← he]
  exact X.tube.shift_coordinates X.base X.hb i _ x hx u

theorem product_metric (i : X.Index) (x : X.Total) (hx : x.proj.2 ∈ X.cover i) (u v : ℝ × X.SpatialChart) :
    X.cylinderMetric i (x.proj.1.val,(X.product x).2.proj) u v =
      (X.tube.metric i).spacetimeMetric x.proj.1.val x.proj.2 u v :=
  ((X.tube.metric i).at_zero hx x.proj.1.property u v).symm

variable {X} (p : X ⟶ Y) (s : ℝ)

/-- The chart differential applies the spatial Jacobian and fixes the time component. -/
def cylinderTangent (i : X.Index) (k : Y.Index) (x : X.Base) : (ℝ × X.SpatialChart) →L[ℝ] (ℝ × Y.SpatialChart) :=
  (ContinuousLinearMap.fst ℝ ℝ X.SpatialChart).prod
    ((fderiv ℝ (Y.tube.chart k ∘ baseMap p ∘ (X.tube.chart i).symm)
      (X.tube.chart i x)).comp (ContinuousLinearMap.snd ℝ ℝ X.SpatialChart))

theorem cylinderTangent_apply (i : X.Index) (k : Y.Index) (x : X.Base) (u : ℝ × X.SpatialChart) :
    cylinderTangent p i k x u =
      StripMap.derivative (coframes := X.tube) (coframes' := Y.tube) (f := baseMap p) i k x u := rfl

theorem translationProd_deriv (i : X.Index) (k : Y.Index) (z : ℝ × X.Base)
    (hx : z.2 ∈ X.cover i) (hy : baseMap p z.2 ∈ Y.cover k) :
    HasFDerivAt (fun y : ℝ × X.SpatialChart =>
      (s + y.1, Y.tube.chart k (baseMap p ((X.tube.chart i).symm y.2))))
        (cylinderTangent p i k z.2) (z.1,X.tube.chart i z.2) := by
  obtain ⟨d,_,_,_⟩ := baseMap_witness p
  exact (hasFDerivAt_fst.const_add s).prodMk
    ((d.spatial i k z.2 hx hy).hasFDerivAt.comp (z.1,X.tube.chart i z.2) (f := Prod.snd)
      hasFDerivAt_snd)

theorem translationProd_coordinates (i : X.Index) (k : Y.Index) (z : ℝ × X.SliceSpace)
    (hx : z.2.proj ∈ X.cover i) (hy : baseMap p z.2.proj ∈ Y.cover k) (u : ℝ × X.SpatialChart) :
    Y.cylinderCoordinates k (s + z.1,restriction p z.2) (cylinderTangent p i k z.2.proj u) =
      X.cylinderCoordinates i z u := by
  obtain ⟨d,_,_,hd⟩ := baseMap_witness p
  have he := d.onStrip_coordinates X.base X.hb Y.base Y.hb i k (X.center z.2) hx hy u
  rw [hd,map_center] at he
  exact he

theorem translationProd_metric (i : X.Index) (k : Y.Index) (z : ℝ × X.Base)
    (hx : z.2 ∈ X.cover i) (hy : baseMap p z.2 ∈ Y.cover k) (u v : ℝ × X.SpatialChart) :
    Y.cylinderMetric k (s + z.1,baseMap p z.2)
      (cylinderTangent p i k z.2 u) (cylinderTangent p i k z.2 v) =
        X.cylinderMetric i z u v := by
  obtain ⟨d,_,_,_⟩ := baseMap_witness p
  exact d.metric i k (zeroTime X.tube.width,z.2) hx hy u v

theorem endMap_coordinates (i : X.Index) (k : Y.Index) (x : X.Total)
    (hx : x.proj.2 ∈ X.cover i) (hy : baseMap p x.proj.2 ∈ Y.cover k) (u : ℝ × X.SpatialChart) :
    Y.cylinderCoordinates k ((endMap p s).partialHomeomorph x) (cylinderTangent p i k x.proj.2 u) =
      X.tube.coordinates X.base X.hb i x u := by
  rw [endMap_apply]
  exact (translationProd_coordinates p s i k (x.proj.1.val,(X.product x).2) hx hy u).trans
    (X.product_coordinates i x hx u)

theorem endMap_metric (i : X.Index) (k : Y.Index) (x : X.Total)
    (hx : x.proj.2 ∈ X.cover i) (hy : baseMap p x.proj.2 ∈ Y.cover k) (u v : ℝ × X.SpatialChart) :
    Y.cylinderMetric k (((endMap p s).partialHomeomorph x).1,((endMap p s).partialHomeomorph x).2.proj)
      (cylinderTangent p i k x.proj.2 u) (cylinderTangent p i k x.proj.2 v) =
        (X.tube.metric i).spacetimeMetric x.proj.1.val x.proj.2 u v := by
  rw [endMap_apply]
  change Y.cylinderMetric k (s + x.proj.1.val,(restriction p (X.product x).2).proj) _ _ = _
  rw [baseMap_proj]
  exact (translationProd_metric p s i k (x.proj.1.val,x.proj.2) hx hy u v).trans
    (X.product_metric i x hx u v)

variable (unitVector : L) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1) (X)

theorem cylinderReflection_deriv (z : ℝ × X.SpatialChart) :
    HasFDerivAt (fun y : ℝ × X.SpatialChart => (s - y.1,y.2)) (timeFlip X.SpatialChart) z :=
  (hasFDerivAt_fst.const_sub s).prodMk hasFDerivAt_snd

theorem cylinderReflection_coordinates (i : X.Index) (z : ℝ × X.SliceSpace) (hx : z.2.proj ∈ X.cover i)
    (u : ℝ × X.SpatialChart) :
    X.cylinderCoordinates i (cylinderReflection unitVector he hL X s z) (timeFlip X.SpatialChart u) =
      X.cylinderCoordinates i z u := by
  let q := X.tube.reflect X.base X.hb unitVector he hL X.unitDet X.unitNormal (X.center z.2)
  have hq : (X.product q).2 = rhoOnSliceBundle unitVector he hL X z.2 := by
    unfold product q center
    rw [TimeDependentCoframes.product_reflect, TimeDependentCoframes.product_center]
    rfl
  rw [cylinderReflection_apply]
  change X.tube.coordinates X.base X.hb i (X.center (rhoOnSliceBundle unitVector he hL X z.2)) _ = _
  rw [← hq, X.product_coordinates i q hx]
  exact X.tube.reflect_coordinates X.base X.hb unitVector he hL X.unitDet X.unitNormal X.timeNormal i
    (X.center z.2) hx u.1 u.2

theorem cylinderReflection_metric (i : X.Index) (z : ℝ × X.Base) (hx : z.2 ∈ X.cover i)
    (u v : ℝ × X.SpatialChart) :
    X.cylinderMetric i (s - z.1,z.2) (timeFlip X.SpatialChart u) (timeFlip X.SpatialChart v) =
      X.cylinderMetric i z u v :=
  (X.tube.metric i).reflection z.2 hx u.1 v.1 u.2 v.2

end Wormholes.PinPlus.PinC.Collar
