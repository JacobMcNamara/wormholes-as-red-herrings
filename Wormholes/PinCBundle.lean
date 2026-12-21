module

public import Wormholes.PinCProjection
public import Wormholes.PinPlusFrameBundle
public import Wormholes.PinPlusBundleCover

/-!
# The double cover of the joint frame and line bundle

The frame and line components of the cocycle live over a common base.
Right multiplication by the central sign interchanges the two lifts of
each frame and line pair.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V]
  {M ChartIndex : Type*} [TopologicalSpace M] {cover : ChartIndex → Set M}
  (cocycle : Cocycle cover (pinC V)) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x,
    x ∈ cover (base x))
  (hc : ∀ i j, ContinuousOn (cocycle.transition i j) (cover i ∩ cover j))

local notation "bundleMap" => cocycle.map (project V)
local notation "bundleCore" => cocycle.core ho base hb hc
local notation "bundleAction" => cocycle.act ho base hb hc

include hc in
theorem project_transition_continuous (i j : ChartIndex) :
    ContinuousOn ((bundleMap).transition i j) (cover i ∩ cover j) :=
  (continuous_project.comp_continuousOn (hc i j)).congr
    fun x _ => cocycle.transition_map (project V) i j x

local notation "hF" => project_transition_continuous cocycle hc

abbrev projectCore : FiberBundleCore ChartIndex M ((V ≃ₗᵢ[ℝ] V) × Circle) :=
  (bundleMap).core ho base hb (hF)

local notation "projectedCore" => projectCore cocycle ho base hb hc

def bundleProject : (bundleCore).TotalSpace → (projectedCore).TotalSpace :=
  cocycle.bundleMap (bundleMap) ho base hb hc (hF) (project V)

local notation "π" => bundleProject cocycle ho base hb hc

theorem bundleProject_proj (p : (bundleCore).TotalSpace) : (projectedCore).proj (π p) = (bundleCore).proj p :=
    rfl

theorem bundleProject_local (i : ChartIndex) (p : (bundleCore).TotalSpace) :
    (projectedCore).localTriv i (π p) = Prod.map id (project V) ((bundleCore).localTriv i p) :=
  cocycle.localTriv_bundleMap (bundleMap) ho base hb hc (hF) (project V) rfl i p

theorem bundleProject_act (p : (bundleCore).TotalSpace) (g : pinC V) :
    π (bundleAction p g) = (bundleMap).act ho base hb (hF) (π p) (project V g) :=
  cocycle.bundleMap_act (bundleMap) ho base hb hc (hF) (project V) p g

theorem bundleProject_surjective : Function.Surjective (π) :=
  cocycle.surjective_bundleMap (bundleMap) ho base hb hc (hF) (project V) project_surjective

theorem bundleProject_covering : IsCoveringMap (π) :=
  cocycle.bundleMap_covering (bundleMap) ho base hb hc (hF) (project V) rfl
    project_covering project_surjective project_discrete_kernel

theorem bundleProject_continuous : Continuous (π) :=
  (bundleProject_covering cocycle ho base hb hc).continuous

theorem bundleProject_deck (p : (bundleCore).TotalSpace) : π (bundleAction p (deck V)) = π p := by
  rw [bundleProject_act, project_deck, Cocycle.act_one]

theorem bundleProject_fiber (p q : (bundleCore).TotalSpace) :
    π q = π p ↔ q = p ∨ q = bundleAction p (deck V) := by
  constructor
  · intro he
    have hp : (bundleCore).proj p = (bundleCore).proj q := congrArg (projectedCore).proj he.symm
    obtain ⟨g, rfl, _⟩ := cocycle.existsUnique_act ho base hb hc p q hp
    rw [bundleProject_act] at he
    have hg : project V g = 1 :=
      ((bundleMap).existsUnique_act ho base hb (hF) (π p) (π p) rfl).unique he
        ((bundleMap).act_one ho base hb (hF) _)
    rcases (project_kernel g).mp hg with rfl | rfl
    · exact .inl (cocycle.act_one ho base hb hc p)
    · exact .inr rfl
  · rintro (rfl | rfl)
    · rfl
    · exact bundleProject_deck cocycle ho base hb hc p

theorem deck_fixed_free (p : (bundleCore).TotalSpace) : bundleAction p (deck V) ≠ p := fun h =>
  deck_ne_one ((cocycle.existsUnique_act ho base hb hc p p rfl).unique h (cocycle.act_one ho base hb hc p))

theorem bundleProject_two (z : (projectedCore).TotalSpace) :
    ∃ p : (bundleCore).TotalSpace, bundleAction p (deck V) ≠ p ∧
      ∀ q : (bundleCore).TotalSpace, π q = z ↔ q = p ∨ q = bundleAction p (deck V) := by
  obtain ⟨p, rfl⟩ := bundleProject_surjective cocycle ho base hb hc z
  exact ⟨p, deck_fixed_free cocycle ho base hb hc p, bundleProject_fiber cocycle ho base hb hc p⟩

def bundleDeck : (bundleCore).TotalSpace ≃ₜ (bundleCore).TotalSpace where
  toFun p := bundleAction p (deck V)
  invFun p := bundleAction p (deck V)
  left_inv p := by simp only [Cocycle.act_mul, deck_square, Cocycle.act_one]
  right_inv p := by simp only [Cocycle.act_mul, deck_square, Cocycle.act_one]
  continuous_toFun := (cocycle.continuous_act ho base hb hc).comp
    (continuous_id.prodMk continuous_const)
  continuous_invFun := (cocycle.continuous_act ho base hb hc).comp
    (continuous_id.prodMk continuous_const)

local notation "Δ" => bundleDeck cocycle ho base hb hc

theorem bundleDeck_apply (p : (bundleCore).TotalSpace) : Δ p = bundleAction p (deck V) := rfl

theorem bundleDeck_square (p : (bundleCore).TotalSpace) : Δ (Δ p) = p := (Δ).symm_apply_apply p

theorem bundleDeck_act (p : (bundleCore).TotalSpace) (g : pinC V) : Δ (bundleAction p g) =
    bundleAction (Δ p) g := by
  rw [bundleDeck_apply, bundleDeck_apply, Cocycle.act_mul, Cocycle.act_mul, deck_central]

end Wormholes.PinPlus.PinC
