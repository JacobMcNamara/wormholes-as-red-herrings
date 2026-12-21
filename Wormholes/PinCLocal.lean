module

public import Wormholes.PinPlusSignedNormal
public import Wormholes.PinCReflection

/-!
# The reflection in local charts of an arbitrary Pinᶜ atlas

Only the frame projection is needed for the orientation and normal.
The atlas itself has transition functions in the quotient group.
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

open scoped Classical
open Submodule

def localReflection (i : ChartIndex) (x : M) : pinC V :=
  if hx : x ∈ cover i then
    incl V (reflectionLift (signedCoord unitVector unitDet unitNormal i x)
      (signedCoord_unit unitVector hd hL unitDet unitNormal i x hx))
  else 1

local notation "localReflectionMap" => localReflection cocycle₂ unitVector hd hL unitDet unitNormal

theorem localReflection_eq (i : ChartIndex) (x : M) (hx : x ∈ cover i) :
    localReflectionMap i x = incl V (reflectionLift (signedCoord unitVector unitDet unitNormal i x)
      (signedCoord_unit unitVector hd hL unitDet unitNormal i x hx)) := dite_eq_left hx

theorem localReflection_overlap (i j : ChartIndex) (x : M) (hx : x ∈ cover i ∩ cover j) :
    cocycle₂.transition i j x * localReflectionMap i x = localReflectionMap j x * cocycle₂.transition i j x := by
  rw [localReflection_eq cocycle₂ unitVector hd hL unitDet unitNormal i x hx.1,
    localReflection_eq cocycle₂ unitVector hd hL unitDet unitNormal j x hx.2]
  apply lift_change
  have h := signedCoord_change unitVector unitDet unitNormal i j x hx
  rw [Cocycle.transition_map] at h
  exact h

theorem localReflection_continuous (i : ChartIndex) : ContinuousOn (localReflectionMap i) (cover i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let s : cover i → {v : V // ‖v‖ = 1} := fun x =>
    ⟨signedCoord unitVector unitDet unitNormal i x, signedCoord_unit unitVector hd hL unitDet unitNormal i
      x x.property⟩
  have hs : Continuous s :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_signedCoord unitVector unitDet unitNormal
      i)).subtype_mk _
  exact (continuous_lift.comp hs).congr (fun x =>
    (localReflection_eq cocycle₂ unitVector hd hL unitDet unitNormal i x x.property).symm)

theorem localReflection_square (i : ChartIndex) (x : M) (hx : x ∈ cover i) :
    localReflectionMap i x * localReflectionMap i x = 1 := by
  rw [localReflection_eq cocycle₂ unitVector hd hL unitDet unitNormal i x hx, lift_square]

theorem localReflection_neg {unitDet' : UnitDetSection smoothModel (cocycle₂.map (frame V)) DetLine}
    {unitNormal' : UnitNormal smoothModel (cocycle₂.map (frame V))} (i : ChartIndex) (x : M) (hx : x ∈ cover i)
    (h : signedCoord unitVector unitDet' unitNormal' i x = -signedCoord unitVector unitDet unitNormal i x) :
    localReflection cocycle₂ unitVector hd hL unitDet' unitNormal' i x = deck V * localReflectionMap i x := by
  rw [localReflection_eq cocycle₂ unitVector hd hL unitDet' unitNormal' i x hx,
    localReflection_eq cocycle₂ unitVector hd hL unitDet unitNormal i x hx,
    ← lift_opposite _ _ (by rw [norm_neg, signedCoord_unit unitVector hd hL unitDet unitNormal i x hx])]
  apply congrArg (incl V)
  exact Subtype.ext (congrArg (ι (form V)) h)

theorem localReflection_bar (i : ChartIndex) (x : M) (hx : x ∈ cover i) :
    localReflection cocycle₂ unitVector hd hL unitDet.opposite unitNormal i x =
      deck V * localReflectionMap i x :=
  localReflection_neg cocycle₂ unitVector hd hL unitDet unitNormal i x hx (signedCoord_opposite_det unitVector
    unitDet unitNormal i x)

theorem localReflection_time (i : ChartIndex) (x : M) (hx : x ∈ cover i) :
    localReflection cocycle₂ unitVector hd hL unitDet unitNormal.opposite i x =
      deck V * localReflectionMap i x :=
  localReflection_neg cocycle₂ unitVector hd hL unitDet unitNormal i x hx (signedCoord_opposite_normal
    unitVector unitDet unitNormal i x)

theorem localReflection_both (i : ChartIndex) (x : M) (hx : x ∈ cover i) :
    localReflection cocycle₂ unitVector hd hL unitDet.opposite unitNormal.opposite i x =
      localReflectionMap i x := by
  rw [localReflection_time cocycle₂ unitVector hd hL unitDet.opposite unitNormal i x hx,
    localReflection_bar cocycle₂ unitVector hd hL unitDet unitNormal i x hx, ← mul_assoc, deck_square, one_mul]

theorem localReflection_project (i : ChartIndex) (x : M) (hx : x ∈ cover i) :
    project V (localReflectionMap i x) = ((ℝ ∙ unitNormal.coord i x)ᗮ.reflection, 1) := by
  have hs := signedCoord_unit unitVector hd hL unitDet unitNormal i x hx
  rw [signedCoord, norm_smul, unitNormal.unit i x hx, mul_one] at hs
  have hs' : inner ℝ unitVector (unitDet.coord i x) ≠ 0 := norm_ne_zero_iff.mp (hs.symm ▸ one_ne_zero)
  rw [localReflection_eq cocycle₂ unitVector hd hL unitDet unitNormal i x hx, project_lift, signedCoord]
  exact congrArg (fun W : Submodule ℝ V => (Wᗮ.reflection, (1 : Circle)))
    (span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hs') (unitNormal.coord i x))

end Wormholes.PinPlus.PinC
