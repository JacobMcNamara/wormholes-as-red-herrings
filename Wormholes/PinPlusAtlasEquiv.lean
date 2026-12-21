module

public import Wormholes.PinPlusAtlasMap

/-!
# A bundle isomorphism over a homeomorphism

Over the inverse base map we use the inverse multiplier with the
source and target charts exchanged. Each pair of charts thus gives
mutually inverse coordinate maps on the corresponding overlap.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.Cocycle.AtlasMap

variable {ChartIndex K M N G : Type*} [Group G] {cover : ChartIndex → Set M} {W : K → Set N}
  {cocycle₁ : Cocycle cover G} {cocycle₂ : Cocycle W G} {f : M → N} (d : AtlasMap cocycle₁ cocycle₂ f)

def inverseMap (r : N → M) (hr : Function.RightInverse r f) : AtlasMap cocycle₂ cocycle₁ r where
  change k i y := (d.change i k (r y))⁻¹
  compat k l i j y hk hl hi hj := by
    have h := d.compat i j k l (r y) hi hj ((hr y).symm ▸ hk) ((hr y).symm ▸ hl)
    rw [hr y] at h
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul]
    exact h.symm

variable [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace G]
  [ContinuousMul G] [ContinuousInv G]
  (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (ha : ∀ i j, ContinuousOn (cocycle₁.transition i j) (cover i ∩ cover j))
  (ho' : ∀ k, IsOpen (W k)) (base' : N → K) (hb' : ∀ y, y ∈ W (base' y))
  (hc : ∀ k l, ContinuousOn (cocycle₂.transition k l) (W k ∩ W l))
  (hf : IsHomeomorph f) (hu : ∀ i k, ContinuousOn (d.change i k) (cover i ∩ f ⁻¹' W k))

local notation "bundleCore₁" => cocycle₁.core ho base hb ha
local notation "bundleCore₂" => cocycle₂.core ho' base' hb' hc
local notation "bundleMap" => d.bundleMap ho base hb ha ho' base' hb' hc

def bundleEquiv (hf : IsHomeomorph f) (hu : ∀ i k, ContinuousOn (d.change i k) (cover i ∩ f ⁻¹' W k)) :
    (bundleCore₁).TotalSpace ≃ₜ (bundleCore₂).TotalSpace where
  toFun := bundleMap
  invFun := (d.inverseMap hf.homeomorph.symm hf.homeomorph.apply_symm_apply).bundleMap
    ho' base' hb' hc ho base hb ha
  left_inv := by
    rintro ⟨x, v⟩
    change G at v
    let r := hf.homeomorph.symm
    have hr : r (f x) = x := hf.homeomorph.symm_apply_apply x
    change (⟨r (f x), (d.change (base (r (f x))) (base' (f x)) (r (f x)))⁻¹ *
      (d.change (base x) (base' (f x)) x * v)⟩ : (bundleCore₁).TotalSpace) = ⟨x,v⟩
    rw [hr, inv_mul_cancel_left]
  right_inv := by
    rintro ⟨y, v⟩
    change G at v
    let r := hf.homeomorph.symm
    have hr : f (r y) = y := hf.homeomorph.apply_symm_apply y
    change (⟨f (r y), d.change (base (r y)) (base' (f (r y))) (r y) *
      ((d.change (base (r y)) (base' y) (r y))⁻¹ * v)⟩ : (bundleCore₂).TotalSpace) = ⟨y,v⟩
    rw [hr, mul_inv_cancel_left]
  continuous_toFun := d.continuous_bundleMap ho base hb ha ho' base' hb' hc hf.continuous hu
  continuous_invFun := by
    refine continuous_bundleMap _ ho' base' hb' hc ho base hb ha hf.homeomorph.symm.continuous ?_
    intro k i
    refine ((hu i k).comp hf.homeomorph.symm.continuous.continuousOn ?_).inv
    intro y hy
    have hr : f (hf.homeomorph.symm y) = y := hf.homeomorph.apply_symm_apply y
    exact ⟨hy.2, show f (hf.homeomorph.symm y) ∈ W k from hr.symm ▸ hy.1⟩

include hf hu in
theorem isHomeomorph_bundleMap : IsHomeomorph (bundleMap) :=
  (d.bundleEquiv ho base hb ha ho' base' hb' hc hf hu).isHomeomorph

end Wormholes.PinPlus.Cocycle.AtlasMap
