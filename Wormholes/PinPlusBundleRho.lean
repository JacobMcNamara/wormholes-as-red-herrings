module

public import Wormholes.PinPlusReflections
public import Wormholes.PinPlusRhoInFrame

/-!
# Equivariance, regularity and the stabilized lift of ρ on every chart

All signs are computed from the frame action. The normal and the
determinant vector are expressed in a common chart.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open scoped Manifold ContDiff

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M] {s : Set M}

open CliffordAlgebra

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

local notation "C[" X "]" => CliffordAlgebra (form X)

variable [FiniteDimensional ℝ V]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}

local notation "π₊" => pinProjection V


namespace PinAtlas

variable (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex)
  (hb : ∀ x, x ∈ cover (base x))

local notation "pinCore" => pinAtlas.pinCore ho base hb
local notation "atlasAction" => pinAtlas.lifts.act ho base hb pinAtlas.continuous

variable (unitNormal : UnitNormal smoothModel cocycle)

local notation "normalMap" => pinAtlas.normalMap ho base hb unitNormal

theorem normalMap_act_pos (p : (pinCore).TotalSpace) (k : pinPlus V)
    (hk : LinearMap.det (π₊ k).toLinearMap = 1) :
    normalMap (atlasAction p k) = atlasAction (normalMap p) k := by
  obtain ⟨x, g⟩ := p
  change pinPlus V at g
  exact congrArg (fun w : pinPlus V => (⟨x, w⟩ : (pinCore).TotalSpace))
    (normalLiftSign_pos g k (unitNormal.coord (base x) x) (unitNormal.unit _ _ (hb x)) hk)

theorem normalMap_act_neg [Nontrivial V] (p : (pinCore).TotalSpace) (k : pinPlus V)
    (hk : LinearMap.det (π₊ k).toLinearMap = -1) :
    normalMap (atlasAction p k) = atlasAction (atlasAction (normalMap p) k) (pinDeck V) := by
  obtain ⟨x, g⟩ := p
  change pinPlus V at g
  exact congrArg (fun w : pinPlus V => (⟨x, w⟩ : (pinCore).TotalSpace))
    (normalLiftSign_neg g k (unitNormal.coord (base x) x) (unitNormal.unit _ _ (hb x)) hk)

theorem normalMap_smooth_section (i : ChartIndex) (p : M → (pinCore).TotalSpace)
    (hp : ∀ x ∈ cover i, (p x).proj = x)
    (hs : ScalarSmoothOn smoothModel (fun x => ((pinCore).localTriv i (p x)).2.val) (cover i)) :
    ScalarSmoothOn smoothModel (fun x => ((pinCore).localTriv i (normalMap (p x))).2.val) (cover i) := by
  refine normalLiftInFrame_smoothOn (g := fun x => ((pinCore).localTriv i (p x)).2)
    (r := fun x => ((pinCore).localTriv i (normalMap (p x))).2) hs (unitNormal.smooth i) (unitNormal.unit i) ?_
  intro x hx
  have hi : (p x).proj ∈ cover i := by rwa [hp x hx]
  rw [normalMap_local pinAtlas ho base hb unitNormal i (p x) hi]
  apply congrArg
  apply Subtype.ext
  exact congrArg (ι (form V)) (congrArg (π₊ ((pinCore).localTriv i (p x)).2).symm
    (congrArg (unitNormal.coord i) (hp x hx)))

variable (unitVector : L)

def localDet (i : ChartIndex) (p : (pinCore).TotalSpace) : L :=
  LinearMap.det (π₊ ((pinCore).localTriv i p).2).toLinearMap • unitVector

local notation "A" => pinAtlas.localDet ho base hb unitVector

theorem normalMap_det (i : ChartIndex) (p : (pinCore).TotalSpace) (hi : p.proj ∈ cover i) :
    A i (normalMap p) = - A i p := by
  rw [localDet, localDet, normalMap_local pinAtlas ho base hb unitNormal i p hi, normalLiftInFrame_det, neg_smul]

variable (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)

local notation "ψ" => pinToSpin V unitVector hd

include hL in
theorem normalMap_rho (i : ChartIndex) (p : (pinCore).TotalSpace) (hi : p.proj ∈ cover i) :
    (ψ ((pinCore).localTriv i (normalMap p)).2).val =
      rho (unitNormal.coord i p.proj) (A i p) * (ψ ((pinCore).localTriv i p).2).val := by
  rw [normalMap_local pinAtlas ho base hb unitNormal i p hi]
  exact normalLiftInFrame_rho unitVector hd hL _ _ _

theorem normalMap_rho_reverse (i : ChartIndex) (p : (pinCore).TotalSpace) (hi : p.proj ∈ cover i) :
    rho (unitNormal.opposite.coord i (normalMap p).proj) (A i (normalMap p)) = rho (unitNormal.coord i p.proj)
      (A i p) := by
  rw [normalMap_det pinAtlas ho base hb unitNormal unitVector i p hi]
  exact rho_neg_both _ _

theorem normalMap_rho_repeat (i : ChartIndex) (p : (pinCore).TotalSpace) (hi : p.proj ∈ cover i) :
    rho (unitNormal.coord i (normalMap p).proj) (A i (normalMap p)) = -rho (unitNormal.coord i p.proj)
      (A i p) := by
  rw [normalMap_det pinAtlas ho base hb unitNormal unitVector i p hi]
  exact rho_neg_det _ _

end PinAtlas

end Wormholes.PinPlus
