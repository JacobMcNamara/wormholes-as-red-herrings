module

public import Wormholes.PinPlusGauge

/-!
# Gauge equivalences between two cocycles on a common cover

Left multiplication in the selected chart intertwines the transition
functions. The same formula holds in every other chart containing the
point. This proves continuity of the map and of its inverse independently
of any regularity of the chosen index.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.Cocycle

open Set Filter
open scoped Topology

variable {ChartIndex M G : Type*} [Group G] [TopologicalSpace M] [TopologicalSpace G] [ContinuousMul G]
  {cover : ChartIndex → Set M} (cocycle₁ cocycle₂ : Cocycle cover G) (ho : ∀ i, IsOpen (cover i))
    (base : M → ChartIndex)
  (hb : ∀ x, x ∈ cover (base x))
  (ha : ∀ i j, ContinuousOn (cocycle₁.transition i j) (cover i ∩ cover j))
  (hc : ∀ i j, ContinuousOn (cocycle₂.transition i j) (cover i ∩ cover j))
  (u : ChartIndex → M → G) (hu : ∀ i, ContinuousOn (u i) (cover i))
  (he : ∀ i j x, x ∈ cover i ∩ cover j → cocycle₂.transition i j x * u i x = u j x * cocycle₁.transition i j x)

local notation "bundleCore₁" => cocycle₁.core ho base hb ha
local notation "bundleCore₂" => cocycle₂.core ho base hb hc

def gaugeMap (p : (bundleCore₁).TotalSpace) : (bundleCore₂).TotalSpace :=
  ⟨p.proj, u (base p.proj) p.proj * (show G from p.snd)⟩

local notation "T" => gaugeMap cocycle₁ cocycle₂ ho base hb ha hc u

include he in
theorem localTriv_gaugeMap (i : ChartIndex) (p : (bundleCore₁).TotalSpace) (hp : p.proj ∈ cover i) :
    (bundleCore₂).localTriv i (T p) = (p.proj, u i p.proj * ((bundleCore₁).localTriv i p).2) := by
  refine Prod.ext rfl ?_
  change cocycle₂.transition (base p.proj) i p.proj * (u (base p.proj) p.proj * (show G from p.snd)) =
    u i p.proj * (cocycle₁.transition (base p.proj) i p.proj * (show G from p.snd))
  rw [← mul_assoc, he (base p.proj) i p.proj ⟨hb _, hp⟩, mul_assoc]

include hu he in
theorem continuous_gaugeMap : Continuous (T) := by
  refine continuous_iff_continuousAt.mpr (fun p => ?_)
  have h := (FiberBundle.continuousAt_totalSpace G (id : (bundleCore₁).TotalSpace → (bundleCore₁).TotalSpace)
    (x₀ := p)).mp continuousAt_id
  refine (FiberBundle.continuousAt_totalSpace G _).mpr ⟨h.1, ?_⟩
  let i := base p.proj
  have hU : cover i ∈ 𝓝 p.proj := (ho i).mem_nhds (hb p.proj)
  have hv : ContinuousAt (fun q : (bundleCore₁).TotalSpace => u i q.proj) p :=
    ((hu i).continuousAt hU).comp h.1
  have hw : ContinuousAt (fun q : (bundleCore₁).TotalSpace => ((bundleCore₁).localTriv i q).2) p := h.2
  change ContinuousAt (fun q : (bundleCore₁).TotalSpace => ((bundleCore₂).localTriv i (T q)).2) p
  refine (hv.mul hw).congr_of_eventuallyEq ?_
  filter_upwards [h.1.preimage_mem_nhds hU] with q hq
  exact congrArg Prod.snd (localTriv_gaugeMap cocycle₁ cocycle₂ ho base hb ha hc u he i q hq)

variable [ContinuousInv G]

/-- The principal bundle isomorphism given by the local multipliers. -/
def gaugeEquiv (hu : ∀ i, ContinuousOn (u i) (cover i))
    (he : ∀ i j x, x ∈ cover i ∩ cover j → cocycle₂.transition i j x * u i x = u j x * cocycle₁.transition
      i j x) :
    (bundleCore₁).TotalSpace ≃ₜ (bundleCore₂).TotalSpace where
  toFun := T
  invFun := gaugeMap cocycle₂ cocycle₁ ho base hb hc ha (fun i x => (u i x)⁻¹)
  left_inv := by
    rintro ⟨x, g⟩
    exact congrArg (fun z : G => (⟨x, z⟩ : (bundleCore₁).TotalSpace))
      (inv_mul_cancel_left (u (base x) x) (show G from g))
  right_inv := by
    rintro ⟨x, g⟩
    exact congrArg (fun z : G => (⟨x, z⟩ : (bundleCore₂).TotalSpace))
      (mul_inv_cancel_left (u (base x) x) (show G from g))
  continuous_toFun := continuous_gaugeMap cocycle₁ cocycle₂ ho base hb ha hc u hu he
  continuous_invFun := by
    refine continuous_gaugeMap cocycle₂ cocycle₁ ho base hb hc ha (fun i x => (u i x)⁻¹)
      (fun i => (hu i).inv) ?_
    intro i j x hx
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← he i j x hx, mul_inv_cancel_right]

local notation "Φ" => gaugeEquiv cocycle₁ cocycle₂ ho base hb ha hc u hu he

theorem gaugeEquiv_apply (p : (bundleCore₁).TotalSpace) :
    Φ p = ⟨p.proj, u (base p.proj) p.proj * (show G from p.snd)⟩ := rfl

theorem gaugeEquiv_symm_apply (q : (bundleCore₂).TotalSpace) :
    (Φ).symm q = ⟨q.proj, (u (base q.proj) q.proj)⁻¹ * (show G from q.snd)⟩ := rfl

theorem gaugeEquiv_proj (p : (bundleCore₁).TotalSpace) : (bundleCore₂).proj (Φ p) = (bundleCore₁).proj p := rfl

theorem gaugeEquiv_act (p : (bundleCore₁).TotalSpace) (g : G) :
    Φ (cocycle₁.act ho base hb ha p g) = cocycle₂.act ho base hb hc (Φ p) g :=
  congrArg (fun w : G => (⟨p.proj, w⟩ : (bundleCore₂).TotalSpace))
    (mul_assoc (u (base p.proj) p.proj) (show G from p.snd) g).symm

theorem localTriv_gaugeEquiv (i : ChartIndex) (p : (bundleCore₁).TotalSpace) (hp : p.proj ∈ cover i) :
    (bundleCore₂).localTriv i (Φ p) = (p.proj, u i p.proj * ((bundleCore₁).localTriv i p).2) :=
  localTriv_gaugeMap cocycle₁ cocycle₂ ho base hb ha hc u he i p hp

end Wormholes.PinPlus.Cocycle
