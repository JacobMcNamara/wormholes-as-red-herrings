module

public import Wormholes.GermTimeReflection
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The derivative of time reflection on the product cylinder

Time reflection negates the tangent vector in the time direction and
leaves the tangent vector in the spatial factor unchanged. Any
representative of its germ has the same derivative along the slice.
-/

public section

namespace Wormholes.Spatial.Germ.Cylinder

open Filter
open scoped Manifold Topology

variable {VectorSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {ModelSpace : Type*} [TopologicalSpace ModelSpace] (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace)
  (X : Type*) [TopologicalSpace X] [ChartedSpace ModelSpace X]

local notation "productModel" => ModelWithCorners.prod (𝓘(ℝ, ℝ)) smoothModel
local notation "D[" p "]" =>
  ContinuousLinearMap.prod (-ContinuousLinearMap.fst ℝ ℝ (TangentSpace smoothModel (Prod.snd p)))
    (ContinuousLinearMap.snd ℝ ℝ (TangentSpace smoothModel (Prod.snd p)))

theorem reflection_hasMFDerivAt (p : ℝ × X) :
    HasMFDerivAt productModel productModel (reflectionHomeomorph X) p D[p] := by
  exact (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := smoothModel) p).neg.prodMk
    (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := smoothModel) p)

theorem reflection_mfderiv_apply (p : ℝ × X) (t : ℝ) (v : TangentSpace smoothModel p.2) :
    mfderiv productModel productModel (reflectionHomeomorph X) p (t, v) = (-t, v) := by
  rw [(reflection_hasMFDerivAt smoothModel X p).mfderiv]
  rfl

theorem reflection_mfderiv_model (p : ℝ × X) (t : ℝ) (v : VectorSpace) :
    mfderiv productModel productModel (reflectionHomeomorph X) p (t, v) = (-t, v) :=
  reflection_mfderiv_apply smoothModel X p t v

variable (f : Map (zero X) (zero X)) (hf : Arrow.mk f = Arrow.mk (reflection X))
  (p : ℝ × X) (hp : p ∈ zero X)

include hf hp

theorem reflection_germ_hasMFDerivAt : HasMFDerivAt productModel productModel f.partialHomeomorph p D[p] := by
  have h : (f.partialHomeomorph : ℝ × X → ℝ × X) =ᶠ[𝓝 p] (reflectionHomeomorph X) :=
    Arrow.mk_eq.mp hf p hp
  exact (reflection_hasMFDerivAt smoothModel X p).congr_of_eventuallyEq h

theorem reflection_germ_mfderiv_apply (t : ℝ) (v : TangentSpace smoothModel p.2) :
    mfderiv productModel productModel f.partialHomeomorph p (t, v) = (-t, v) := by
  rw [(reflection_germ_hasMFDerivAt smoothModel X f hf p hp).mfderiv]
  rfl

theorem reflection_germ_mfderiv_model (t : ℝ) (v : VectorSpace) :
    mfderiv productModel productModel f.partialHomeomorph p (t, v) = (-t, v) :=
  reflection_germ_mfderiv_apply smoothModel X f hf p hp t v

end Wormholes.Spatial.Germ.Cylinder
