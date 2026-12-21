module

public import Wormholes.PinPlusGerm
public import Wormholes.PinPlusCylinderFrame
public import Wormholes.GermCylinderDerivative

/-!
# Comparison with the tangent action of a collar reflection

The derivative and the projected action agree in any adapted
orthonormal coordinates. The derivative on the slice is independent
of the representative of the underlying germ.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open scoped Manifold ContDiff

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M] {s : Set M}

open CliffordAlgebra

variable {V DetLine : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]

local notation "C[" X "]" => CliffordAlgebra (form X)

variable [FiniteDimensional ℝ V]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}

local notation "π₊" => pinProjection V


namespace PinAtlas

variable (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex)
  (hb : ∀ x, x ∈ cover (base x))

local notation "pinCore" => pinAtlas.pinCore ho base hb
local notation "frameCore" => pinAtlas.frameCore ho base hb

variable [FiniteDimensional ℝ DetLine] (unitVector : DetLine) (hd : ‖unitVector‖ = 1)
  (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel cocycle DetLine) (unitNormal : UnitNormal smoothModel cocycle)


variable [Nontrivial V]

local notation "rhoExtension" => pinAtlas.extendRho ho base hb unitVector hd hL unitDet unitNormal

open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

local notation "π" => pinAtlas.project ho base hb
local notation "frameReflection" => pinAtlas.frameReflection ho base hb unitNormal


open Submodule

local notation "productModel" => ModelWithCorners.prod (𝓘(ℝ, ℝ)) smoothModel

theorem frameReflection_deriv (i : ChartIndex) (q : (frameCore).TotalSpace) (hi : q.proj ∈ cover i)
    (c : (ℝ × VectorSpace) ≃ₗ[ℝ] V) (hc : c (1, 0) = unitNormal.coord i q.proj)
    (hp : ∀ v, inner ℝ (unitNormal.coord i q.proj) (c (0, v)) = 0)
    (s : ℝ) (w : V) :
    ((frameCore).localTriv i (frameReflection q)).2 w =
      c (mfderiv productModel productModel (reflectionHomeomorph M) (s, q.proj)
        (c.symm (((frameCore).localTriv i q).2 w))) := by
  rw [frameReflection_local pinAtlas ho base hb unitNormal i q hi]
  generalize ((frameCore).localTriv i q).2 = f
  change (Submodule.orthogonal (ℝ ∙ unitNormal.coord i q.proj : Submodule ℝ V)).reflection (f w) = _
  obtain ⟨⟨t, v⟩, hx⟩ := c.surjective (f w)
  rw [← hx, LinearEquiv.symm_apply_apply, reflection_mfderiv_model]
  exact cylinder_frame_reflection c _ (unitNormal.unit _ _ hi) hc hp t v

theorem rhoGerm_deriv (f : Map (zero M) (zero M))
    (hf : Arrow.mk f = Arrow.mk (reflection M))
    (i : ChartIndex) (p : (pinCore).TotalSpace) (hi : p.proj ∈ cover i)
    (c : (ℝ × VectorSpace) ≃ₗ[ℝ] V) (hc : c (1, 0) = unitNormal.coord i p.proj)
    (hp : ∀ v, inner ℝ (unitNormal.coord i p.proj) (c (0, v)) = 0) (w : V) :
    ((frameCore).localTriv i (π (rhoExtension p))).2 w =
      c (mfderiv productModel productModel f.partialHomeomorph (0, p.proj) (c.symm (((frameCore).localTriv i (π p)).2 w))) := by
  rw [project_extendRho, pinAtlas.frameReflection_deriv ho base hb unitNormal i (π p) hi c hc hp 0 w]
  change c (mfderiv productModel productModel (reflectionHomeomorph M) (0,p.proj)
    (c.symm (((frameCore).localTriv i (π p)).2 w))) = _
  obtain ⟨t,v⟩ := c.symm (((frameCore).localTriv i (π p)).2 w)
  rw [reflection_mfderiv_model, reflection_germ_mfderiv_model smoothModel M f hf (0,p.proj) rfl]

end PinAtlas

end Wormholes.PinPlus
