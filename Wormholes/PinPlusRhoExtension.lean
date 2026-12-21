module

public import Wormholes.PinPlusCompare
public import Wormholes.PinPlusSpinRhoIdentities

/-!
# Extending ρ from the oriented frames to the Pin⁺ bundle

On each oriented frame apply the lifted normal reflection.
Equivariance determines the extension to the entire bundle.
The result is an involutive homeomorphism, with its action on
both orientation reductions specified below.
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
local notation "atlasAction" => pinAtlas.lifts.act ho base hb pinAtlas.continuous

variable [FiniteDimensional ℝ DetLine] (unitVector : DetLine) (hd : ‖unitVector‖ = 1)
  (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel cocycle DetLine) (unitNormal : UnitNormal smoothModel cocycle)

local notation "orientedFrame" => pinAtlas.oriented ho base hb unitVector
local notation "normalMap" => pinAtlas.normalMap ho base hb unitNormal
local notation "spinAtlas" => pinAtlas.toSpin unitVector hd hL
local notation "spinMap" => pinAtlas.spinMap ho base hb unitVector hd hL
local notation "spinReflection" => SpinAtlas.bundleRho unitNormal unitDet (pinAtlas.toSpin unitVector hd hL)
  ho base hb

theorem spinRho_preserves (p : (pinCore).TotalSpace) :
    ∃ q : (pinCore).TotalSpace, spinMap q = spinReflection (spinMap p) := by
  rcases pinAtlas.oriented_cases ho base hb unitVector unitDet hd hL p with h|h
  · exact ⟨normalMap p, pinAtlas.spinMap_bundleRho ho base hb unitVector hd hL unitDet unitNormal p h⟩
  · refine ⟨pinAtlas.normalMap ho base hb unitNormal.opposite p, ?_⟩
    rw [pinAtlas.spinMap_bundleRho ho base hb unitVector hd hL unitDet.opposite unitNormal.opposite p h,
      SpinAtlas.bundleRho_both]

def extendRho (p : (pinCore).TotalSpace) : (pinCore).TotalSpace :=
  (pinAtlas.spinRho_preserves ho base hb unitVector hd hL unitDet unitNormal p).choose

local notation "rhoExtension" => pinAtlas.extendRho ho base hb unitVector hd hL unitDet unitNormal

theorem spinMap_extendRho (p : (pinCore).TotalSpace) : spinMap (rhoExtension p) = spinReflection (spinMap p) :=
  (pinAtlas.spinRho_preserves ho base hb unitVector hd hL unitDet unitNormal p).choose_spec

theorem extendRho_on (p : (pinCore).TotalSpace) (hp : p ∈ orientedFrame unitDet) : rhoExtension p =
    normalMap p := by
  apply pinAtlas.spinMap_injective ho base hb unitVector hd hL
  rw [spinMap_extendRho, pinAtlas.spinMap_bundleRho ho base hb unitVector hd hL unitDet unitNormal p hp]

theorem extendRho_on_opposite (p : (pinCore).TotalSpace) (hp : p ∈ orientedFrame unitDet.opposite) :
    rhoExtension p = pinAtlas.normalMap ho base hb unitNormal.opposite p := by
  apply pinAtlas.spinMap_injective ho base hb unitVector hd hL
  rw [spinMap_extendRho, pinAtlas.spinMap_bundleRho ho base hb unitVector hd hL unitDet.opposite
    unitNormal.opposite p hp,
    SpinAtlas.bundleRho_both]

theorem extendRho_proj (p : (pinCore).TotalSpace) : (pinCore).proj (rhoExtension p) = (pinCore).proj p :=
  congrArg ((spinAtlas).spinCore ho base hb).proj (pinAtlas.spinMap_extendRho ho base hb unitVector hd hL
    unitDet unitNormal p)

theorem extendRho_equivariant (p : (pinCore).TotalSpace) (k : pinPlus V) :
    rhoExtension (atlasAction p k) = atlasAction (rhoExtension p) k := by
  apply pinAtlas.spinMap_injective ho base hb unitVector hd hL
  rw [spinMap_extendRho, spinMap_act, spinMap_act, spinMap_extendRho, SpinAtlas.bundleRho_act]

theorem extendRho_unique (f : (pinCore).TotalSpace → (pinCore).TotalSpace)
    (he : ∀ p k, f (atlasAction p k) = atlasAction (f p) k) (hf : ∀ p ∈ orientedFrame unitDet, f p =
      normalMap p) : f = rhoExtension := by
  funext p
  obtain ⟨q, hq, hp⟩ := pinAtlas.oriented_surjective ho base hb unitVector unitDet hd hL unitNormal p.proj
  obtain ⟨k, hk, _⟩ := pinAtlas.lifts.existsUnique_act ho base hb pinAtlas.continuous q p hp
  rw [← hk, he, extendRho_equivariant, hf q hq, pinAtlas.extendRho_on ho base hb unitVector hd hL unitDet
    unitNormal q hq]

theorem extendRho_involutive : Function.Involutive (rhoExtension) := by
  intro p
  apply pinAtlas.spinMap_injective ho base hb unitVector hd hL
  rw [spinMap_extendRho, spinMap_extendRho, SpinAtlas.bundleRho_square]

theorem extendRho_both : pinAtlas.extendRho ho base hb unitVector hd hL unitDet.opposite unitNormal.opposite =
    rhoExtension := by
  funext p
  apply pinAtlas.spinMap_injective ho base hb unitVector hd hL
  rw [spinMap_extendRho, spinMap_extendRho, SpinAtlas.bundleRho_both]

theorem extendRho_one :
    pinAtlas.extendRho ho base hb unitVector hd hL unitDet unitNormal.opposite =
      pinAtlas.extendRho ho base hb unitVector hd hL unitDet.opposite unitNormal := by
  funext p
  apply pinAtlas.spinMap_injective ho base hb unitVector hd hL
  rw [spinMap_extendRho, spinMap_extendRho, SpinAtlas.bundleRho_one]

variable [Nontrivial V]

theorem extendRho_opposite (p : (pinCore).TotalSpace) :
    pinAtlas.extendRho ho base hb unitVector hd hL unitDet.opposite unitNormal p = atlasAction (rhoExtension p)
      (pinDeck V) := by
  apply pinAtlas.spinMap_injective ho base hb unitVector hd hL
  rw [spinMap_extendRho, spinMap_act, spinMap_extendRho,
    (spinAtlas).bundleRho_orientation ho base hb unitNormal unitDet unitVector hd]

theorem continuous_extendRho : Continuous (rhoExtension) := by
  refine (pinAtlas.spinMap_isEmbedding ho base hb unitVector hd hL).isInducing.continuous_iff.mpr ?_
  have he : (spinMap) ∘ (rhoExtension) = (spinReflection) ∘ (spinMap) :=
    funext (pinAtlas.spinMap_extendRho ho base hb unitVector hd hL unitDet unitNormal)
  rw [he]
  exact ((spinAtlas).bundleRho_continuous unitNormal unitDet ho base hb).comp (pinAtlas.spinMap_continuous
    ho base hb unitVector hd hL)

def rhoEquiv : (pinCore).TotalSpace ≃ₜ (pinCore).TotalSpace where
  toFun := rhoExtension
  invFun := rhoExtension
  left_inv := pinAtlas.extendRho_involutive ho base hb unitVector hd hL unitDet unitNormal
  right_inv := pinAtlas.extendRho_involutive ho base hb unitVector hd hL unitDet unitNormal
  continuous_toFun := pinAtlas.continuous_extendRho ho base hb unitVector hd hL unitDet unitNormal
  continuous_invFun := pinAtlas.continuous_extendRho ho base hb unitVector hd hL unitDet unitNormal

end PinAtlas

end Wormholes.PinPlus
