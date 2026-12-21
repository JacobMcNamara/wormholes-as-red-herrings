module

public import Wormholes.PinCLocal
public import Wormholes.PinCBundle
public import Wormholes.PinPlusSignedStabilization

/-!
# Equivariant reflection on the coupled bundle

The local multipliers give one automorphism of the total space. Its
characterization uses the stabilized rotation in each chart and does
not require choosing representatives of the transition functions.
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
local notation "Δ" => bundleDeck cocycle₂ ho base hb hc
local notation "localReflectionMap" => localReflection cocycle₂ unitVector hd hL unitDet unitNormal

theorem localReflection_stabilizes (i : ChartIndex) (x : M) (hx : x ∈ cover i) (y : pinC V) :
    y = localReflectionMap i x ↔ ∃ q, y = incl V q ∧ pinToSpin V unitVector hd q =
      localRho unitNormal unitDet i x := by
  rw [localReflection_eq cocycle₂ unitVector hd hL unitDet unitNormal i x hx]
  exact signedCoord_iff unitVector hd hL unitDet unitNormal i x hx y

def bundleRho : (bundleCore).TotalSpace ≃ₜ (bundleCore).TotalSpace where
  toFun := cocycle₂.gauge ho base hb hc (localReflectionMap)
  invFun := cocycle₂.gauge ho base hb hc (localReflectionMap)
  left_inv := cocycle₂.gauge_twice ho base hb hc _ _ (localReflection_square cocycle₂ unitVector hd hL unitDet
    unitNormal)
  right_inv := cocycle₂.gauge_twice ho base hb hc _ _ (localReflection_square cocycle₂ unitVector hd hL
    unitDet unitNormal)
  continuous_toFun := cocycle₂.continuous_gauge ho base hb hc _ (localReflection_continuous cocycle₂ unitVector
    hd hL unitDet unitNormal)
    (localReflection_overlap cocycle₂ unitVector hd hL unitDet unitNormal)
  continuous_invFun := cocycle₂.continuous_gauge ho base hb hc _ (localReflection_continuous cocycle₂
    unitVector hd hL unitDet unitNormal)
    (localReflection_overlap cocycle₂ unitVector hd hL unitDet unitNormal)

local notation "bundleReflection" => bundleRho cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal

theorem bundleRho_square (p : (bundleCore).TotalSpace) : bundleReflection (bundleReflection p) = p :=
    (bundleReflection).symm_apply_apply p

theorem bundleRho_proj (p : (bundleCore).TotalSpace) : (bundleCore).proj (bundleReflection p) =
    (bundleCore).proj p := rfl

theorem bundleRho_act (p : (bundleCore).TotalSpace) (g : pinC V) : bundleReflection (bundleAction p g) =
    bundleAction (bundleReflection p) g :=
  cocycle₂.gauge_act ho base hb hc _ p g

theorem bundleRho_local (i : ChartIndex) (p : (bundleCore).TotalSpace) (hp : p.proj ∈ cover i) :
    (bundleCore).localTriv i (bundleReflection p) = (p.proj, localReflectionMap i p.proj *
      ((bundleCore).localTriv i p).2) :=
  cocycle₂.localTriv_gauge ho base hb hc _ (localReflection_overlap cocycle₂ unitVector hd hL unitDet
    unitNormal) i p hp

theorem bundleRho_stabilized_unique (f : (bundleCore).TotalSpace → (bundleCore).TotalSpace)
    (h : ∀ (i : ChartIndex) (p : (bundleCore).TotalSpace), p.proj ∈ cover i →
      ∃ q, pinToSpin V unitVector hd q = localRho unitNormal unitDet i p.proj ∧
      (bundleCore).localTriv i (f p) = (p.proj, incl V q * ((bundleCore).localTriv i p).2)) :
    f = ⇑(bundleReflection) := by
  funext p
  obtain ⟨q, hq, he⟩ := h (base p.proj) p (hb _)
  have hr : incl V q = localReflectionMap (base p.proj) p.proj :=
    (localReflection_stabilizes cocycle₂ unitVector hd hL unitDet unitNormal _ _ (hb _) _).mpr ⟨q, rfl, hq⟩
  have hf : (f p).proj = p.proj := congrArg Prod.fst he
  apply ((bundleCore).localTriv (base p.proj)).injOn
  · change (f p).proj ∈ cover (base p.proj)
    rw [hf]
    exact hb _
  · exact hb _
  rw [hr] at he
  exact he.trans (bundleRho_local cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal _ p (hb _)).symm

theorem bundleRho_bar (p : (bundleCore).TotalSpace) :
    bundleRho cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite unitNormal p =
      Δ (bundleReflection p) := by
  obtain ⟨x, g⟩ := p
  apply congrArg (fun w : pinC V => (⟨x, w⟩ : (bundleCore).TotalSpace))
  change localReflection cocycle₂ unitVector hd hL unitDet.opposite unitNormal (base x) x *
    (show pinC V from g) =
    localReflectionMap (base x) x * (show pinC V from g) * deck V
  rw [localReflection_bar cocycle₂ unitVector hd hL unitDet unitNormal _ _ (hb _), mul_assoc, deck_central]

theorem bundleRho_both (p : (bundleCore).TotalSpace) :
    bundleRho cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite unitNormal.opposite p =
      bundleReflection p := by
  obtain ⟨x, g⟩ := p
  exact congrArg (fun w : pinC V => (⟨x, w * (show pinC V from g)⟩ : (bundleCore).TotalSpace))
    (localReflection_both cocycle₂ unitVector hd hL unitDet unitNormal _ _ (hb x))

theorem bundleRho_both_eq_id (p : (bundleCore).TotalSpace) :
    bundleRho cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite unitNormal.opposite (bundleReflection
      p) = p := by
  rw [bundleRho_both, bundleRho_square]

theorem bundleRho_conjugate_eq_deck (p : (bundleCore).TotalSpace) :
    bundleRho cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite unitNormal (bundleReflection p) =
      Δ p := by
  rw [bundleRho_bar, bundleRho_square]

end Wormholes.PinPlus.PinC
