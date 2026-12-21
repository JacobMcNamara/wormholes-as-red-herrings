module

public import Wormholes.PinPlusRotationLift
public import Wormholes.PinPlusPrincipalCover

/-!
# Lifting 2π rotations in a frame bundle

Path uniqueness on the closed interval suffices. At each starting
frame one may choose an independent ordered orthonormal pair.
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


variable [Nontrivial V] (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (cover i)) (base : M →
  ChartIndex) (hb : ∀ x, x ∈ cover (base x))

/-- Endpoint characterization by the existence of a continuous lift on the
specified interval. -/
def RotationEndpoint {P Q : Type*} [TopologicalSpace P] (π : P → Q) (p : P)
    (γ : ℝ → Q) (q : P) : Prop :=
  ∃ f : ℝ → P, ContinuousOn f (Set.Icc 0 (2 * Real.pi)) ∧ f 0 = p ∧
    (∀ t ∈ Set.Icc 0 (2 * Real.pi), π (f t) = γ t) ∧ f (2 * Real.pi) = q

theorem rotationEndpoint_iff {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {π : P → Q} (hπ : IsCoveringMap π) {p : P} {γ : ℝ → Q}
    (f : ℝ → P) (hf : Continuous f) (h₀ : f 0 = p) (hp : ∀ t, π (f t) = γ t)
    (q : P) : RotationEndpoint π p γ q ↔ q = f (2 * Real.pi) := by
  constructor
  · rintro ⟨g, hg, hg₀, hgπ, rfl⟩
    let S := Set.Icc 0 (2 * Real.pi)
    have h : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hi : (0 : ℝ) ∈ S := Set.left_mem_Icc.mpr h
    have hj : 2 * Real.pi ∈ S := Set.right_mem_Icc.mpr h
    have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have he : S.domRestrict g = S.domRestrict f :=
      hπ.eq_of_comp_eq (continuousOn_iff_continuous_domRestrict.mp hg)
        (hf.comp continuous_subtype_val)
        (funext fun t => (hgπ t t.property).trans (hp t).symm) ⟨0, hi⟩
        (hg₀.trans h₀.symm)
    exact congrFun he ⟨_, hj⟩
  · rintro rfl
    exact ⟨f, hf.continuousOn, h₀, fun t _ => hp t, rfl⟩

local notation "pinCore" => pinAtlas.pinCore ho base hb
local notation "atlasAction" => pinAtlas.lifts.act ho base hb pinAtlas.continuous


namespace PinAtlas

variable (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)

local notation "rotationLift" => rotationLift v w hv hw hvw

include hv hw hvw in
theorem rotation_endpoint (p q : (pinCore).TotalSpace) :
    RotationEndpoint (pinAtlas.project ho base hb) p
        (fun t => cocycle.act ho base hb pinAtlas.frame_continuous (pinAtlas.project ho base hb p)
          (planeRotation v w t)) q ↔
      q = atlasAction p (pinDeck V) := by
  have hc : Continuous (fun t => atlasAction p (rotationLift t)) :=
    (pinAtlas.lifts.continuous_act ho base hb pinAtlas.continuous).comp
      (continuous_const.prodMk (continuous_rotationLift v w hv hw hvw))
  have hz : atlasAction p (rotationLift 0) = p := by rw [rotationLift_zero, Cocycle.act_one]
  refine (rotationEndpoint_iff (pinAtlas.project_covering ho base hb) _ hc hz ?_ q).trans ?_
  · intro t
    rw [project_act, rotationLift_projects]
  · rw [rotationLift_full]

end PinAtlas

end Wormholes.PinPlus
