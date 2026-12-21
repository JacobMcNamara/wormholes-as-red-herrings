module

public import Wormholes.PinPlusFrameRotation
public import Wormholes.PinPlusCollarRhoIdentities

/-!
# The lift of a 2π rotation acts by θ

Rotate a frame and lift the path to Pin⁺. On a nonempty collar its
endpoint detects (ρ_{B̄}^∨)⁻¹ ∘ ρ_B, which acts by the nontrivial
deck transformation. The composite ρ_{B̄^∨} ∘ ρ_B acts as the identity.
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

variable [FiniteDimensional ℝ DetLine] (unitVector : DetLine) (hd : ‖unitVector‖ = 1)
  (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel cocycle DetLine) (unitNormal : UnitNormal smoothModel cocycle)


variable [Nontrivial V]


open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

local notation "π" => pinAtlas.project ho base hb


open CategoryTheory


local notation "orientedCover" => pinAtlas.orientedCover ho base hb unitVector unitDet unitNormal
local notation "ρ₀" => pinAtlas.rhoOnCover ho base hb unitVector hd hL unitDet unitNormal
local notation "ρ₁" => pinAtlas.rhoOnConjugate ho base hb unitVector hd hL unitDet unitNormal
local notation "ρ₂" => pinAtlas.rhoOnConjugateDual ho base hb unitVector hd hL unitDet unitNormal
local notation "α" => OrientedCoverWithNormal.comparison (ρ₀) (ρ₂)
local notation "β" => OrientedCoverWithNormal.comparison (ρ₀) (CategoryTheory.Functor.map
  (OrientedCoverWithNormal.reverseArrowOfTime V) (ρ₁))

variable (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)
  (g : pinAtlas.orientedCover ho base hb unitVector unitDet unitNormal ⟶ pinAtlas.orientedCover ho base hb
    unitVector unitDet unitNormal)

include hv hw hvw in
theorem rotationEndpoint_iff_inverse_dual :
    (g.germ.down = Arrow.refl _ ∧
      ∀ p : (pinCore).TotalSpace, RotationEndpoint (π) p
        (fun t => cocycle.act ho base hb pinAtlas.frame_continuous (π p) (planeRotation v w t))
        (actionOnZeroSlice g.germ.top p)) ↔ β = g ≫ (orientedCover).doubleConjugation := by
  refine (pinAtlas.eq_interchange_iff_rotationEndpoint ho base hb unitVector unitDet unitNormal v w hv hw
    hvw g).symm.trans ?_
  exact Iff.trans ((cancel_mono (orientedCover).doubleConjugation).symm) (by
    exact Iff.trans (eq_comm) (by rw [pinAtlas.inverseDualCompRho_eq_twist ho base hb unitVector hd hL unitDet unitNormal]))

include hv hw hvw in
theorem rotationEndpoint_twist (h : g.germ.down = Arrow.refl _)
    (ht : ∀ p : (pinCore).TotalSpace, RotationEndpoint (π) p
      (fun t => cocycle.act ho base hb pinAtlas.frame_continuous (π p) (planeRotation v w t))
      (actionOnZeroSlice g.germ.top p)) :
    α = g ≫ β := by
  have he := (pinAtlas.eq_interchange_iff_rotationEndpoint ho base hb unitVector unitDet unitNormal v w hv
    hw hvw g).mpr ⟨h, ht⟩
  subst g
  exact pinAtlas.twist_eq_deck ho base hb unitVector hd hL unitDet unitNormal

include hv hw hvw in
theorem rotationEndpoint_ne_doubleRho [Nonempty M] (h : g.germ.down = Arrow.refl _)
    (ht : ∀ p : (pinCore).TotalSpace, RotationEndpoint (π) p
      (fun t => cocycle.act ho base hb pinAtlas.frame_continuous (π p) (planeRotation v w t))
      (actionOnZeroSlice g.germ.top p)) :
    α ≠ g ≫ (orientedCover).doubleConjugation := by
  exact fun h' => pinAtlas.inverseDualCompRho_ne_doubleRho ho base hb unitVector hd hL unitDet unitNormal
    (h'.trans ((pinAtlas.rotationEndpoint_iff_inverse_dual ho base hb unitVector hd hL unitDet unitNormal v
      w hv hw hvw g).mp ⟨h, ht⟩).symm)

end PinAtlas

end Wormholes.PinPlus
