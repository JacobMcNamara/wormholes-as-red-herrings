module

public import Wormholes.PinPlusReflections

/-!
# Descent of the lifted normal reflection to orthogonal frames

The base frame transformation is multiplication by the normal reflection.
Its continuity follows from the Pin covering. Both coorientations induce
the same involution on orthogonal frames.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinAtlas

open Submodule

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}
  (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x,
    x ∈ cover (base x))
  (unitNormal : UnitNormal smoothModel cocycle)

local notation "pinCore" => pinAtlas.pinCore ho base hb
local notation "frameCore" => pinAtlas.frameCore ho base hb
local notation "π" => pinAtlas.project ho base hb
local notation "normalMap" => pinAtlas.normalMap ho base hb unitNormal

/-- Reflect the orthogonal frame in the coordinates of the selected chart. -/
def frameReflectionMap (q : (frameCore).TotalSpace) : (frameCore).TotalSpace :=
  ⟨q.proj, (ℝ ∙ unitNormal.coord (base q.proj) q.proj)ᗮ.reflection * (show V ≃ₗᵢ[ℝ] V from q.snd)⟩

local notation "r" => pinAtlas.frameReflectionMap ho base hb unitNormal

theorem project_normalMap_aux (p : (pinCore).TotalSpace) : π (normalMap p) = r (π p) := by
  obtain ⟨x, g⟩ := p
  change pinPlus V at g
  exact congrArg (fun f : V ≃ₗᵢ[ℝ] V => (⟨x, f⟩ : (frameCore).TotalSpace))
    (normalLiftInFrame_projection g (unitNormal.coord (base x) x) (unitNormal.unit _ _ (hb x)))

variable [Nontrivial V]

theorem frameReflectionMap_involutive : Function.Involutive (r) := by
  intro q
  obtain ⟨p, rfl⟩ := pinAtlas.project_surjective ho base hb q
  rw [← project_normalMap_aux, ← project_normalMap_aux, normalMap_repeat_project]

theorem continuous_frameReflectionMap : Continuous (r) := by
  have h := pinAtlas.project_covering ho base hb
  apply (h.isQuotientMap (pinAtlas.project_surjective ho base hb)).continuous_iff.mpr
  have he : (r) ∘ (π) = (π) ∘ (normalMap) :=
    funext fun p => (pinAtlas.project_normalMap_aux ho base hb unitNormal p).symm
  rw [he]
  exact h.continuous.comp (pinAtlas.continuous_normalMap ho base hb unitNormal)

/-- The orthogonal frame involution covered by the lifted normal map. -/
def frameReflection : (frameCore).TotalSpace ≃ₜ (frameCore).TotalSpace where
  toFun := r
  invFun := r
  left_inv := pinAtlas.frameReflectionMap_involutive ho base hb unitNormal
  right_inv := pinAtlas.frameReflectionMap_involutive ho base hb unitNormal
  continuous_toFun := pinAtlas.continuous_frameReflectionMap ho base hb unitNormal
  continuous_invFun := pinAtlas.continuous_frameReflectionMap ho base hb unitNormal

local notation "frameReflection" => pinAtlas.frameReflection ho base hb unitNormal

theorem project_normalMap (p : (pinCore).TotalSpace) : π (normalMap p) = frameReflection (π p) :=
  pinAtlas.project_normalMap_aux ho base hb unitNormal p

theorem frameReflection_square (q : (frameCore).TotalSpace) : frameReflection (frameReflection q) = q :=
  (frameReflection).left_inv q

theorem frameReflection_proj (q : (frameCore).TotalSpace) : (frameCore).proj (frameReflection q) = (frameCore).proj q := rfl

theorem frameReflection_local (i : ChartIndex) (q : (frameCore).TotalSpace) (hi : q.proj ∈ cover i) :
    ((frameCore).localTriv i (frameReflection q)).2 = (ℝ ∙ unitNormal.coord i q.proj)ᗮ.reflection * ((frameCore).localTriv
      i q).2 := by
  obtain ⟨p, rfl⟩ := pinAtlas.project_surjective ho base hb q
  rw [← project_normalMap]
  exact pinAtlas.normalMap_projection ho base hb unitNormal i p hi

theorem frameReflection_opposite : pinAtlas.frameReflection ho base hb unitNormal.opposite = frameReflection := by
  apply Homeomorph.ext
  intro q
  obtain ⟨p, rfl⟩ := pinAtlas.project_surjective ho base hb q
  apply (frameReflection).injective
  rw [frameReflection_square]
  have he := congrArg (π) (pinAtlas.normalMap_reverse ho base hb unitNormal.opposite p)
  rwa [UnitNormal.opposite_twice, project_normalMap, project_normalMap] at he

end Wormholes.PinPlus.PinAtlas
