module

public import Wormholes.PinPlusHermitianStructure
public import Wormholes.GermCoverHermitianStructure

/-!
# The identity and the twist on a Pin⁺ collar

Use the same atlas throughout. After the identification B^∨∨ = B
both composites have target B̄̄. Under B̄̄ = B the equations read

* ρ_{B̄^∨} ∘ ρ_B = id_B,
* (ρ_{B̄}^∨)⁻¹ ∘ ρ_B = θ_B.

The identification of the second composite uses the action on the
covering space, including the deck transformation.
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


local notation "rhoGerm" => pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet unitNormal
local notation "δ" => pinAtlas.deckGerm ho base hb

open CategoryTheory


local notation "orientedCover" => pinAtlas.orientedCover ho base hb unitVector unitDet unitNormal
local notation "ρ₀" => pinAtlas.rhoOnCover ho base hb unitVector hd hL unitDet unitNormal
local notation "rhoGerm₁" => pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet.opposite unitNormal
local notation "rhoGerm₂" => pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet.opposite unitNormal.opposite

def rhoOnConjugate : OrientedCoverWithNormal.Hermitian (orientedCover).conjugate :=
  OrientedCoverWithNormal.reindex (pinAtlas.orientedCover_bar ho base hb unitVector hd hL unitDet unitNormal)
    (pinAtlas.rhoOnCover ho base hb unitVector hd hL unitDet.opposite unitNormal)

def rhoOnConjugateDual : OrientedCoverWithNormal.Hermitian (orientedCover).conjugate.reversed :=
  OrientedCoverWithNormal.reindex (pinAtlas.orientedCover_both ho base hb unitVector hd hL unitDet unitNormal)
    (pinAtlas.rhoOnCover ho base hb unitVector hd hL unitDet.opposite unitNormal.opposite)

local notation "ρ₁" => pinAtlas.rhoOnConjugate ho base hb unitVector hd hL unitDet unitNormal
local notation "ρ₂" => pinAtlas.rhoOnConjugateDual ho base hb unitVector hd hL unitDet unitNormal

theorem rhoOnConjugate_top : (ρ₁).germ.top = rhoGerm₁ := by
  have h := OrientedCoverWithNormal.forget_reindex (pinAtlas.orientedCover_bar ho base hb unitVector hd hL
    unitDet unitNormal)
    (pinAtlas.rhoOnCover ho base hb unitVector hd hL unitDet.opposite unitNormal)
  change (ρ₁).germ = (𝟙 (pinAtlas.collarCover ho base hb)) ≫
    (pinAtlas.rhoOnCover ho base hb unitVector hd hL unitDet.opposite unitNormal).germ ≫
      (𝟙 (pinAtlas.collarCover ho base hb)) at h
  erw [Category.id_comp, Category.comp_id] at h
  exact congrArg DoubleCover.Change.top h

theorem rhoOnConjugateDual_top : (ρ₂).germ.top = rhoGerm₂ := by
  have h := OrientedCoverWithNormal.forget_reindex (pinAtlas.orientedCover_both ho base hb unitVector hd hL
    unitDet unitNormal)
    (pinAtlas.rhoOnCover ho base hb unitVector hd hL unitDet.opposite unitNormal.opposite)
  change (ρ₂).germ = (𝟙 (pinAtlas.collarCover ho base hb)) ≫
    (pinAtlas.rhoOnCover ho base hb unitVector hd hL unitDet.opposite unitNormal.opposite).germ ≫
    (𝟙 (pinAtlas.collarCover ho base hb)) at h
  erw [Category.id_comp, Category.comp_id] at h
  exact congrArg DoubleCover.Change.top h

theorem doubleRho_eq_doubleConjugation :
    OrientedCoverWithNormal.comparison (ρ₀) (ρ₂) = (orientedCover).doubleConjugation := by
  apply OrientedCoverWithNormal.Change.ext
  erw [OrientedCoverWithNormal.comparison_top, rhoOnConjugateDual_top,
    OrientedCoverWithNormal.doubleConjugation_top]
  exact pinAtlas.rhoGerm_both_eq_id ho base hb unitVector hd hL unitDet unitNormal

theorem inverseDualCompRho_eq_twist :
    OrientedCoverWithNormal.comparison (ρ₀) ((OrientedCoverWithNormal.reverseArrowOfTime V).map (ρ₁)) =
      (orientedCover).interchange ≫ (orientedCover).doubleConjugation := by
  apply OrientedCoverWithNormal.Change.ext
  erw [OrientedCoverWithNormal.comparison_top]
  change (rhoGerm).trans (ρ₁).germ.top = (δ).trans (orientedCover).doubleConjugation.germ.top
  erw [rhoOnConjugate_top, OrientedCoverWithNormal.doubleConjugation_top, Arrow.trans_refl]
  exact pinAtlas.rhoGerm_conjugate_eq_deck ho base hb unitVector hd hL unitDet unitNormal

theorem twist_eq_deck :
    OrientedCoverWithNormal.comparison (ρ₀) (ρ₂) = (orientedCover).interchange ≫
      OrientedCoverWithNormal.comparison (ρ₀) ((OrientedCoverWithNormal.reverseArrowOfTime V).map (ρ₁)) := by
  rw [doubleRho_eq_doubleConjugation, inverseDualCompRho_eq_twist, ← Category.assoc,
    OrientedCoverWithNormal.interchange_square, Category.id_comp]

theorem rhoOnConjugate_eq :
    (OrientedCoverWithNormal.bar V).map (ρ₀) ≫ (orientedCover).conjugate.conjugate.reversed.interchange = (ρ₁) := by
  apply OrientedCoverWithNormal.Change.ext
  erw [rhoOnConjugate_top]
  exact pinAtlas.rhoGerm_vertical ho base hb unitVector hd hL unitDet unitNormal

theorem rhoOnConjugateDual_eq :
    (OrientedCoverWithNormal.reverseArrowOfTime V).map ((OrientedCoverWithNormal.bar V).map (ρ₀)) = (ρ₂) := by
  apply OrientedCoverWithNormal.Change.ext
  erw [rhoOnConjugateDual_top]
  exact (pinAtlas.rhoGerm_both ho base hb unitVector hd hL unitDet unitNormal).symm

theorem inverseDualCompRho_ne_doubleRho [Nonempty M] :
    OrientedCoverWithNormal.comparison (ρ₀) (ρ₂) ≠
      OrientedCoverWithNormal.comparison (ρ₀) ((OrientedCoverWithNormal.reverseArrowOfTime V).map (ρ₁)) := by
  let p : (pinCore).TotalSpace := ⟨Classical.choice ‹Nonempty M›, (1 : pinPlus V)⟩
  let : Nonempty (orientedCover).cover.total.slice := ⟨zeroHomeomorph _ p⟩
  rw [doubleRho_eq_doubleConjugation, inverseDualCompRho_eq_twist]
  exact OrientedCoverWithNormal.doubleConjugation_ne_deck

end PinAtlas

end Wormholes.PinPlus
