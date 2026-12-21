module

public import Wormholes.PinPlusFrameBundle
public import Wormholes.PinPlusBundleCover

/-!
# The Pin bundle is a double cover of its orthogonal frame bundle

The degree and the central involution are computed in each fiber.
The covering theorem concerns the topologies on the total spaces.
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
local notation "frameCore" => pinAtlas.frameCore ho base hb
local notation "atlasAction" => pinAtlas.lifts.act ho base hb pinAtlas.continuous

def project : (pinCore).TotalSpace → (frameCore).TotalSpace :=
  pinAtlas.lifts.bundleMap cocycle ho base hb pinAtlas.continuous pinAtlas.frame_continuous π₊

local notation "p" => pinAtlas.project ho base hb

theorem project_local (i : ChartIndex) (u : (pinCore).TotalSpace) :
    (frameCore).localTriv i (p u) = Prod.map id π₊ ((pinCore).localTriv i u) :=
  pinAtlas.lifts.localTriv_bundleMap cocycle ho base hb pinAtlas.continuous pinAtlas.frame_continuous π₊
    pinAtlas.map_projection i u

theorem project_act (u : (pinCore).TotalSpace) (g : pinPlus V) :
    p (atlasAction u g) = cocycle.act ho base hb pinAtlas.frame_continuous (p u) (π₊ g) :=
  pinAtlas.lifts.bundleMap_act cocycle ho base hb pinAtlas.continuous pinAtlas.frame_continuous π₊ u g

theorem project_surjective : Function.Surjective (p) :=
  pinAtlas.lifts.surjective_bundleMap cocycle ho base hb pinAtlas.continuous pinAtlas.frame_continuous π₊
    pinProjection_surjective

variable [Nontrivial V]

theorem project_covering : IsCoveringMap (p) :=
  pinAtlas.lifts.bundleMap_covering cocycle ho base hb pinAtlas.continuous pinAtlas.frame_continuous π₊
    pinAtlas.map_projection pinProjection_covering pinProjection_surjective pinProjection_discrete_kernel

theorem project_deck (u : (pinCore).TotalSpace) : p (atlasAction u (pinDeck V)) = p u := by
  rw [project_act, pinProjection_deck, Cocycle.act_one]

theorem project_two (z : (frameCore).TotalSpace) :
    ∃ u : (pinCore).TotalSpace, atlasAction u (pinDeck V) ≠ u ∧
      ∀ v : (pinCore).TotalSpace, p v = z ↔ v = u ∨ v = atlasAction u (pinDeck V) := by
  obtain ⟨u, rfl⟩ := pinAtlas.project_surjective ho base hb z
  refine ⟨u, fun h => pinDeck_ne_one
    ((pinAtlas.lifts.existsUnique_act ho base hb pinAtlas.continuous u u rfl).unique h
      (pinAtlas.lifts.act_one ho base hb pinAtlas.continuous u)), ?_⟩
  intro v
  constructor
  · intro h
    have hu : (pinCore).proj u = (pinCore).proj v := congrArg (frameCore).proj h.symm
    obtain ⟨g, rfl, _⟩ := pinAtlas.lifts.existsUnique_act ho base hb pinAtlas.continuous u v hu
    rw [project_act] at h
    have hg : π₊ g = 1 :=
      (cocycle.existsUnique_act ho base hb pinAtlas.frame_continuous (p u) (p u) rfl).unique h
        (cocycle.act_one ho base hb pinAtlas.frame_continuous _)
    rcases (pinProjection_kernel g).mp hg with h1 | h1
    · left; rw [show g = 1 from Subtype.ext h1, Cocycle.act_one]
    · right; rw [show g = pinDeck V from Subtype.ext h1]
  · rintro (rfl | rfl)
    · rfl
    · exact pinAtlas.project_deck ho base hb u

end PinAtlas

end Wormholes.PinPlus
