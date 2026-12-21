module

public import Wormholes.PinCHermitianStructure
public import Wormholes.GermCoverHermitianStructure

/-!
# The identity and the twist on a Pinᶜ collar

Use the same atlas throughout. After the identification B^∨∨ = B
both composites have target B̄̄. Under B̄̄ = B the equations read

* ρ_{B̄^∨} ∘ ρ_B = id_B,
* (ρ_{B̄}^∨)⁻¹ ∘ ρ_B = θ_B.

The identification of the second composite uses the action on the
covering space, including the deck transformation.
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


open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

local notation "δ" => deckGerm cocycle₂ ho base hb hc

local notation "A" => rhoGerm cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal
local notation "rhoGerm₁" => rhoGerm cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite unitNormal
local notation "rhoGerm₂" => rhoGerm cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite unitNormal.opposite

open CategoryTheory

local notation "L₀" => orientedCover cocycle₂ ho base hb hc unitVector unitDet unitNormal
local notation "ρ₀" => rhoOnCover cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal

def rhoOnConjugate : OrientedCoverWithNormal.Hermitian (L₀).conjugate :=
  OrientedCoverWithNormal.reindex (orientedCover_bar cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal)
    (rhoOnCover cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite unitNormal)

def rhoOnConjugateDual : OrientedCoverWithNormal.Hermitian (L₀).conjugate.reversed :=
  OrientedCoverWithNormal.reindex (orientedCover_both cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal)
    (rhoOnCover cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite unitNormal.opposite)

local notation "ρ₁" => rhoOnConjugate cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal
local notation "ρ₂" => rhoOnConjugateDual cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal

theorem rhoOnConjugate_top : (ρ₁).germ.top = rhoGerm₁ := by
  have h := OrientedCoverWithNormal.forget_reindex (orientedCover_bar cocycle₂ ho base hb hc unitVector hd
    hL unitDet unitNormal)
    (rhoOnCover cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite unitNormal)
  change (ρ₁).germ = (𝟙 (collarCover cocycle₂ ho base hb hc)) ≫
    (rhoOnCover cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite unitNormal).germ ≫
      (𝟙 (collarCover cocycle₂ ho base hb hc)) at h
  erw [Category.id_comp, Category.comp_id] at h
  exact congrArg DoubleCover.Change.top h

theorem rhoOnConjugateDual_top : (ρ₂).germ.top = rhoGerm₂ := by
  have h := OrientedCoverWithNormal.forget_reindex (orientedCover_both cocycle₂ ho base hb hc unitVector hd
    hL unitDet unitNormal)
    (rhoOnCover cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite unitNormal.opposite)
  change (ρ₂).germ = (𝟙 (collarCover cocycle₂ ho base hb hc)) ≫
    (rhoOnCover cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite unitNormal.opposite).germ ≫
    (𝟙 (collarCover cocycle₂ ho base hb hc)) at h
  erw [Category.id_comp, Category.comp_id] at h
  exact congrArg DoubleCover.Change.top h

theorem doubleRho_eq_doubleConjugation :
    OrientedCoverWithNormal.comparison (ρ₀) (ρ₂) = (L₀).doubleConjugation := by
  apply OrientedCoverWithNormal.Change.ext
  erw [OrientedCoverWithNormal.comparison_top, rhoOnConjugateDual_top,
    OrientedCoverWithNormal.doubleConjugation_top]
  exact rhoGerm_both_eq_id cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal

theorem inverseDualCompRho_eq_twist :
    OrientedCoverWithNormal.comparison (ρ₀) ((OrientedCoverWithNormal.reverseArrowOfTime V).map (ρ₁)) =
      (L₀).interchange ≫ (L₀).doubleConjugation := by
  apply OrientedCoverWithNormal.Change.ext
  erw [OrientedCoverWithNormal.comparison_top]
  change (A).trans (ρ₁).germ.top = (δ).trans (L₀).doubleConjugation.germ.top
  erw [rhoOnConjugate_top, OrientedCoverWithNormal.doubleConjugation_top, Arrow.trans_refl]
  exact rhoGerm_conjugate_eq_deck cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal

theorem twist_eq_deck :
    OrientedCoverWithNormal.comparison (ρ₀) (ρ₂) = (L₀).interchange ≫
      OrientedCoverWithNormal.comparison (ρ₀) ((OrientedCoverWithNormal.reverseArrowOfTime V).map (ρ₁)) := by
  rw [doubleRho_eq_doubleConjugation, inverseDualCompRho_eq_twist, ← Category.assoc,
    OrientedCoverWithNormal.interchange_square, Category.id_comp]

theorem rhoOnConjugate_eq :
    (OrientedCoverWithNormal.bar V).map (ρ₀) ≫ (L₀).conjugate.conjugate.reversed.interchange = (ρ₁) := by
  apply OrientedCoverWithNormal.Change.ext
  erw [rhoOnConjugate_top]
  exact rhoGerm_vertical cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal

theorem rhoOnConjugateDual_eq :
    (OrientedCoverWithNormal.reverseArrowOfTime V).map ((OrientedCoverWithNormal.bar V).map (ρ₀)) = (ρ₂) := by
  apply OrientedCoverWithNormal.Change.ext
  erw [rhoOnConjugateDual_top]
  exact (rhoGerm_both cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal).symm

theorem inverseDualCompRho_ne_doubleRho [Nonempty M] :
    OrientedCoverWithNormal.comparison (ρ₀) (ρ₂) ≠
      OrientedCoverWithNormal.comparison (ρ₀) ((OrientedCoverWithNormal.reverseArrowOfTime V).map (ρ₁)) := by
  let p : (bundleCore).TotalSpace := ⟨Classical.choice ‹Nonempty M›, (1 : pinC V)⟩
  let : Nonempty (L₀).cover.total.slice := ⟨zeroHomeomorph _ p⟩
  rw [doubleRho_eq_doubleConjugation, inverseDualCompRho_eq_twist]
  exact OrientedCoverWithNormal.doubleConjugation_ne_deck

end Wormholes.PinPlus.PinC
