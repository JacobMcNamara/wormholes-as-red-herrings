module

public import Wormholes.PinCCylinderCoordinates
public import Wormholes.PinCCollarDetLineConnection
public import Wormholes.PinCCylinderBoundaryGluing
public import Wormholes.PinCCylinderReflectionGerms

/-!
# The pulled back connection and the gluing isomorphism

The transition determined by the boundary identifications is an actual change of
the coupled source. It preserves the tangent coordinates, the metric,
and the connection on the complex determinant line everywhere on the translated overlap.
The same connection is preserved by the ambient mirror.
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


variable (unitVector : L) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)

theorem cylinderReflection_center (x : X.SliceSpace) :
    X.center (rhoOnSliceBundle unitVector he hL X x) = reflect unitVector he hL X (X.center x) := by
  apply X.product.injective
  rw [product_center, reflect, product, X.tube.product_reflect, center, X.tube.product_center]
  exact Prod.ext (Subtype.ext (show (0 : ℝ) = -0 by simp)) rfl

theorem cylinderReflection_horizontal (a : ℝ) (i : X.Index) (p : ℝ → ℝ × X.SliceSpace)
    {s : ℝ} (hx : (p s).2.proj ∈ X.cover i)
    (hc : ContinuousAt (fun r => (p r).2.proj) s)
    (hd : DifferentiableAt ℝ (fun r => X.tube.chart i (p r).2.proj) s) :
    X.cylinderHorizontal i (cylinderReflection unitVector he hL X a ∘ p) s ↔ X.cylinderHorizontal i p s := by
  let q := fun r => X.center (p r).2
  have h : (fun r => X.center ((cylinderReflection unitVector he hL X a ∘ p) r).2) =
    reflect unitVector he hL X ∘ q :=
    funext fun r => cylinderReflection_center unitVector he hL (p r).2
  rw [cylinderHorizontal, h]
  exact X.tube.reflect_horizontal X.base X.hb unitVector he hL X.unitDet X.unitNormal X.symmetry i q hx hc
    ((differentiableAt_const (c := (0 : ℝ))).prodMk hd)

theorem cylinderReflection_act (a : ℝ) (x : ℝ × X.SliceSpace) (g : pinC V) :
    cylinderReflection unitVector he hL X a (x.1,X.tube.fixed.sliceAct X.base X.hb x.2 g) =
      ((cylinderReflection unitVector he hL X a x).1,
        X.tube.fixed.sliceAct X.base X.hb (cylinderReflection unitVector he hL X a x).2 g) := by
  rw [cylinderReflection_apply, cylinderReflection_apply]
  exact Prod.ext rfl (bundleRho_act X.tube.fixed.slice X.tube.isOpen X.base X.hb
    X.tube.fixed.sliceContinuous unitVector he hL X.unitDet X.unitNormal x.2 g)

variable (p : BoundaryIdentifications X Y) (q : BoundaryIdentifications Y Z)

local notation "F" => gluingIso p q

theorem gluingIso_horizontal (a : ℝ) (i : p.representative.Index) (k : q.representative.Index)
    (γ : ℝ → ℝ × p.representative.SliceSpace) {s : ℝ}
    (hx : (γ s).2.proj ∈ p.representative.cover i)
    (hy : baseMap (F) (γ s).2.proj ∈ q.representative.cover k)
    (hc : ContinuousAt (fun r => (γ r).2.proj) s)
    (hd : DifferentiableAt ℝ (fun r => p.representative.tube.chart i (γ r).2.proj) s) :
    q.representative.cylinderHorizontal k ((translationProdMap a 0 (restriction (F))).partialHomeomorph ∘ γ) s ↔
      p.representative.cylinderHorizontal i γ s :=
  cylinderHorizontal_map (F) i k γ (fun r => 0 + ((γ r).1 - a)) hx hy hc hd

theorem gluingIso_coordinates (a : ℝ) (i : p.representative.Index) (k : q.representative.Index)
    (x : ℝ × p.representative.SliceSpace) (hx : x.2.proj ∈ p.representative.cover i)
    (hy : baseMap (F) x.2.proj ∈ q.representative.cover k) (u : ℝ × p.representative.SpatialChart) :
    q.representative.cylinderCoordinates k ((translationProdMap a 0 (restriction (F))).partialHomeomorph x)
      (cylinderTangent (F) i k x.2.proj u) = p.representative.cylinderCoordinates i x u :=
  translationProd_coordinates (F) (-a) i k x hx hy u

theorem gluingIso_metric (a : ℝ) (i : p.representative.Index) (k : q.representative.Index)
    (x : ℝ × p.representative.Base) (hx : x.2 ∈ p.representative.cover i)
    (hy : baseMap (F) x.2 ∈ q.representative.cover k) (u v : ℝ × p.representative.SpatialChart) :
    q.representative.cylinderMetric k ((translationProdMap a 0 (baseMap (F))).partialHomeomorph x)
      (cylinderTangent (F) i k x.2 u) (cylinderTangent (F) i k x.2 v) =
        p.representative.cylinderMetric i x u v :=
  translationProd_metric (F) (-a) i k x hx hy u v

end Wormholes.PinPlus.PinC.Collar
