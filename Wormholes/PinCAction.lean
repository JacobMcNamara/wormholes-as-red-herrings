module

public import Wormholes.PinCBundleRho
public import Wormholes.PinCLabels

/-!
# The two orientation reductions under the reflection

On the positive reduction the lift is right multiplication by the
Clifford normal in frame coordinates. Reversing the orientation changes
that lift by the shared, nontrivial central sign.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

open scoped Manifold ContDiff

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M] {s : Set M}

open CliffordAlgebra

variable {V DetLine : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]

local notation "C[" X "]" => CliffordAlgebra (form X)

variable [FiniteDimensional ℝ V]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle₁ : Cocycle cover (V ≃ₗᵢ[ℝ] V)}

local notation "π₊" => pinProjection V


variable [Nontrivial V] (cocycle₂ : Cocycle cover (pinC V))
variable (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (hc : ∀ i j, ContinuousOn (cocycle₂.transition i j) (cover i ∩ cover j))

variable (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (cocycle₂.map (frame V)) DetLine) (unitNormal : UnitNormal smoothModel
    (cocycle₂.map (frame V)))

local notation "bundleCore" => cocycle₂.core ho base hb hc
local notation "bundleAction" => cocycle₂.act ho base hb hc
local notation "localReflectionMap" => localReflection cocycle₂ unitVector hd hL unitDet unitNormal

local notation "bundleReflection" => bundleRho cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal

local notation "Y" => oriented cocycle₂ ho base hb hc unitVector
local notation "normalSection" => frameNormal cocycle₂ ho base hb hc unitNormal

open Submodule

theorem localReflection_frame (i : ChartIndex) (x : M) (hx : x ∈ cover i) :
    frame V (localReflectionMap i x) = (ℝ ∙ unitNormal.coord i x)ᗮ.reflection :=
  congrArg Prod.fst (localReflection_project cocycle₂ unitVector hd hL unitDet unitNormal i x hx)

theorem bundleRho_exchange (p : (bundleCore).TotalSpace) : bundleReflection p ∈ Y unitDet.opposite ↔
    p ∈ Y unitDet := by
  let i := base p.proj
  let g := (show pinC V from p.snd)
  change LinearMap.det (frame V (localReflectionMap i p.proj * g)).toLinearMap • unitVector =
    -unitDet.coord i p.proj ↔
    LinearMap.det (frame V g).toLinearMap • unitVector = unitDet.coord i p.proj
  rw [map_mul]
  change LinearMap.det ((frame V (localReflectionMap i p.proj)).toLinearMap.comp
    (frame V g).toLinearMap) • unitVector = _ ↔ _
  rw [LinearMap.det_comp, localReflection_frame cocycle₂ unitVector hd hL unitDet unitNormal i p.proj (hb _),
    hyperplane_det _ (unitNormal.unit i p.proj (hb _)), mul_smul, neg_one_smul, neg_inj]

theorem bundleRho_normal (p : (bundleCore).TotalSpace) : normalSection (bundleReflection p) =
    -(normalSection p) := by
  let i := base p.proj
  let g := (show pinC V from p.snd)
  change (frame V (localReflectionMap i p.proj * g)).symm (unitNormal.coord i p.proj) =
    -((frame V g).symm (unitNormal.coord i p.proj))
  rw [map_mul, localReflection_frame cocycle₂ unitVector hd hL unitDet unitNormal i p.proj (hb _)]
  change (frame V g).symm ((ℝ ∙ unitNormal.coord i p.proj)ᗮ.reflection.symm (unitNormal.coord i p.proj)) = _
  rw [reflection_symm, reflection_orthogonalComplement_singleton_eq_neg, map_neg]

theorem bundleRho_on_oriented (p : (bundleCore).TotalSpace) (hp : p ∈ Y unitDet) :
    bundleReflection p = bundleAction p (incl V (reflectionLift (normalSection p)
      (frameNormal_unit cocycle₂ ho base hb hc unitNormal p))) := by
  let i := base p.proj
  let g := (show pinC V from p.snd)
  have hg : LinearMap.det (frame V g).toLinearMap • unitVector = unitDet.coord i p.proj := hp
  have hw : signedCoord unitVector unitDet unitNormal i p.proj =
      LinearMap.det (frame V g).toLinearMap • frame V g (normalSection p) := by
    change signedCoord unitVector unitDet unitNormal i p.proj =
      LinearMap.det (frame V g).toLinearMap •
        frame V g ((frame V g).symm (unitNormal.coord i p.proj))
    rw [signedCoord, ← hg, real_inner_smul_right, real_inner_self_eq_norm_sq, hd,
      one_pow, mul_one, LinearIsometryEquiv.apply_symm_apply]
  refine congrArg (fun y : pinC V => (⟨p.proj, y⟩ : (bundleCore).TotalSpace)) ?_
  change localReflectionMap i p.proj * g = g * incl V (reflectionLift (normalSection p) _)
  rw [localReflection_eq cocycle₂ unitVector hd hL unitDet unitNormal i p.proj (hb _)]
  exact (lift_change g _ _ _ _ hw).symm

theorem bundleRho_on_opposite (p : (bundleCore).TotalSpace) (hp : p ∈ Y unitDet.opposite) :
    bundleReflection p = bundleAction p (incl V (reflectionLift (normalSection p)
      (frameNormal_unit cocycle₂ ho base hb hc unitNormal p)) *
      phase V (-1)) := by
  have h := bundleRho_on_oriented cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite unitNormal p hp
  rw [bundleRho_bar] at h
  rw [← deck_phase, ← Cocycle.act_mul, ← h]
  exact (bundleDeck_square cocycle₂ ho base hb hc (bundleReflection p)).symm

end Wormholes.PinPlus.PinC
