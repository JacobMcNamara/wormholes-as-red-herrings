module

public import Wormholes.PinPlusRhoExtension

/-!
# Comparison with ρ on the conjugate object

Restriction of the equivariant extension to the opposite orientation
and construction using the opposite orientation are distinct operations.
Their ratio on frames is the nontrivial central deck transformation.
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

variable [Nontrivial V]

local notation "rhoExtension" => pinAtlas.extendRho ho base hb unitVector hd hL unitDet unitNormal
local notation "reflectionEquiv" => pinAtlas.rhoEquiv ho base hb unitVector hd hL unitDet unitNormal
local notation "deckTransformation" => pinDeck V

theorem extendRho_deck (p : (pinCore).TotalSpace) :
    pinAtlas.extendRho ho base hb unitVector hd hL unitDet.opposite unitNormal (rhoExtension p) =
      atlasAction p (deckTransformation) := by
  rw [extendRho_opposite, pinAtlas.extendRho_involutive ho base hb unitVector hd hL unitDet unitNormal p]

theorem deck_fixed_free (p : (pinCore).TotalSpace) : atlasAction p (deckTransformation) ≠ p := by
  intro he
  exact pinDeck_ne_one ((pinAtlas.lifts.existsUnique_act ho base hb pinAtlas.continuous p p rfl).unique he
    (pinAtlas.lifts.act_one ho base hb pinAtlas.continuous p))

def deckEquiv : (pinCore).TotalSpace ≃ₜ (pinCore).TotalSpace where
  toFun p := atlasAction p (deckTransformation)
  invFun p := atlasAction p (deckTransformation)
  left_inv p := by simp only [Cocycle.act_mul, pinDeck_square, Cocycle.act_one]
  right_inv p := by simp only [Cocycle.act_mul, pinDeck_square, Cocycle.act_one]
  continuous_toFun := (pinAtlas.lifts.continuous_act ho base hb pinAtlas.continuous).comp
    (continuous_id.prodMk continuous_const)
  continuous_invFun := (pinAtlas.lifts.continuous_act ho base hb pinAtlas.continuous).comp
    (continuous_id.prodMk continuous_const)

theorem rhoEquiv_symm : (reflectionEquiv).symm = reflectionEquiv := rfl

theorem rhoEquiv_both : pinAtlas.rhoEquiv ho base hb unitVector hd hL unitDet.opposite unitNormal.opposite =
    reflectionEquiv :=
  Homeomorph.ext fun p => congrFun (pinAtlas.extendRho_both ho base hb unitVector hd hL unitDet unitNormal) p

theorem rhoEquiv_one : pinAtlas.rhoEquiv ho base hb unitVector hd hL unitDet unitNormal.opposite =
    pinAtlas.rhoEquiv ho base hb unitVector hd hL unitDet.opposite unitNormal :=
  Homeomorph.ext fun p => congrFun (pinAtlas.extendRho_one ho base hb unitVector hd hL unitDet unitNormal) p

theorem rhoEquiv_opposite : pinAtlas.rhoEquiv ho base hb unitVector hd hL unitDet.opposite unitNormal =
    (reflectionEquiv).trans (pinAtlas.deckEquiv ho base hb) :=
  Homeomorph.ext (pinAtlas.extendRho_opposite ho base hb unitVector hd hL unitDet unitNormal)

theorem rhoEquiv_exchange (p : (pinCore).TotalSpace) :
    reflectionEquiv p ∈ orientedFrame unitDet.opposite ↔ p ∈ orientedFrame unitDet := by
  constructor
  · intro hp
    rcases pinAtlas.oriented_cases ho base hb unitVector unitDet hd hL p with h|h
    · exact h
    have hi := (pinAtlas.normalMap_oriented ho base hb unitVector unitDet.opposite unitNormal.opposite p).mpr h
    rw [UnitDetSection.opposite_twice, ← pinAtlas.extendRho_on_opposite ho base hb unitVector hd hL unitDet
      unitNormal p h] at hi
    exact False.elim (Set.disjoint_left.mp (pinAtlas.oriented_disjoint ho base hb unitVector unitDet) hi hp)
  · intro h
    change rhoExtension p ∈ orientedFrame unitDet.opposite
    rw [pinAtlas.extendRho_on ho base hb unitVector hd hL unitDet unitNormal p h]
    exact (pinAtlas.normalMap_oriented ho base hb unitVector unitDet unitNormal p).mpr h

theorem bundleRho_on_conjugate (p : (pinCore).TotalSpace) (hp : p ∈ orientedFrame unitDet.opposite) :
    reflectionEquiv p = atlasAction (normalMap p) (deckTransformation) := by
  have he := pinAtlas.extendRho_opposite ho base hb unitVector hd hL unitDet unitNormal p
  rw [pinAtlas.extendRho_on ho base hb unitVector hd hL unitDet.opposite unitNormal p hp] at he
  change rhoExtension p = _
  rw [he, Cocycle.act_mul, pinDeck_square, Cocycle.act_one]

theorem bundleRho_on_conjugate_ne (p : (pinCore).TotalSpace) (hp : p ∈ orientedFrame unitDet.opposite) :
    reflectionEquiv p ≠ normalMap p := by
  rw [pinAtlas.bundleRho_on_conjugate ho base hb unitVector hd hL unitDet unitNormal p hp]
  exact pinAtlas.deck_fixed_free ho base hb _

end PinAtlas

end Wormholes.PinPlus
