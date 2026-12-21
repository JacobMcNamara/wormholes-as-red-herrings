module

public import Wormholes.PinPlusReduction
public import Wormholes.PinPlusSpinExtension

/-!
# Restricting the lifted reflection to an oriented reduction

The map to the stabilized spin bundle intertwines the lifted
reflections. We verify the identity and the central deck
transformation in that same bundle.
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

local notation "orientedFrame" => pinAtlas.oriented ho base hb unitVector
local notation "normalMap" => pinAtlas.normalMap ho base hb unitNormal
local notation "spinAtlas" => pinAtlas.toSpin unitVector hd hL
local notation "spinCore" => SpinAtlas.spinCore (pinAtlas.toSpin unitVector hd hL) ho base hb
local notation "ψ" => pinToSpin V unitVector hd
local notation "spinMap" => pinAtlas.spinMap ho base hb unitVector hd hL
local notation "spinReflection" => SpinAtlas.bundleRho unitNormal unitDet (pinAtlas.toSpin unitVector hd hL)
  ho base hb

theorem spinMap_bundleRho (p : (pinCore).TotalSpace) (hp : p ∈ orientedFrame unitDet) : spinMap (normalMap p) =
    spinReflection (spinMap p) := by
  obtain ⟨x, g⟩ := p
  change pinPlus V at g
  let i := base x
  have hx : x ∈ cover i := hb x
  have he : LinearMap.det (π₊ g).toLinearMap • unitVector = unitDet.coord i x := by
    have h := hp i hx
    change LinearMap.det (π₊ (pinAtlas.lifts.transition i i x * g)).toLinearMap • unitVector =
      unitDet.coord i x at h
    rwa [pinAtlas.lifts.transition_self i x hx, one_mul] at h
  refine congrArg (fun w : spinGroup (form (Stabilized V DetLine)) => (⟨x, w⟩ : (spinCore).TotalSpace))
    (show ψ (g * normalLiftInFrame g (unitNormal.coord i x) (unitNormal.unit i x hx)) =
      localRho unitNormal unitDet i x * ψ g from ?_)
  apply Subtype.ext
  change _ = (localRho unitNormal unitDet i x).val * (ψ g).val
  rw [normalLiftInFrame_rho unitVector hd hL, he, localRho_val unitNormal unitDet i x hx]

theorem spinMap_both_eq_id (p : (pinCore).TotalSpace) (hp : p ∈ orientedFrame unitDet) :
    spinMap (pinAtlas.normalMap ho base hb unitNormal.opposite (normalMap p)) =
      (spinAtlas).bundleRho unitNormal.opposite unitDet.opposite ho base hb (spinReflection (spinMap p)) := by
  rw [spinMap_bundleRho pinAtlas ho base hb unitVector hd hL unitDet.opposite unitNormal.opposite _
      ((pinAtlas.normalMap_oriented ho base hb unitVector unitDet unitNormal p).mpr hp),
    spinMap_bundleRho pinAtlas ho base hb unitVector hd hL unitDet unitNormal p hp]

variable [Nontrivial V]

theorem spinMap_conjugate_eq_deck (p : (pinCore).TotalSpace) (hp : p ∈ orientedFrame unitDet) :
    (spinAtlas).bundleRho unitNormal unitDet.opposite ho base hb (spinReflection (spinMap p)) =
      (spinAtlas).lifts.act ho base hb (spinAtlas).continuous (spinMap p) (ψ (pinDeck V)) := by
  rw [← spinMap_bundleRho pinAtlas ho base hb unitVector hd hL unitDet unitNormal p hp,
    ← spinMap_bundleRho pinAtlas ho base hb unitVector hd hL unitDet.opposite unitNormal _
      ((pinAtlas.normalMap_oriented ho base hb unitVector unitDet unitNormal p).mpr hp),
    normalMap_repeat, spinMap_act]

theorem spinMap_conjugate_ne_id (p : (pinCore).TotalSpace) (hp : p ∈ orientedFrame unitDet) :
    (spinAtlas).bundleRho unitNormal unitDet.opposite ho base hb (spinReflection (spinMap p)) ≠ spinMap p := by
  rw [← spinMap_bundleRho pinAtlas ho base hb unitVector hd hL unitDet unitNormal p hp,
    ← spinMap_bundleRho pinAtlas ho base hb unitVector hd hL unitDet.opposite unitNormal _
      ((pinAtlas.normalMap_oriented ho base hb unitVector unitDet unitNormal p).mpr hp)]
  exact fun h => pinAtlas.normalMap_repeat_ne ho base hb unitNormal p
    (pinAtlas.spinMap_injective ho base hb unitVector hd hL h)

end PinAtlas

end Wormholes.PinPlus
