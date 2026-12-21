module

public import Wormholes.PinPlusPrincipal

/-!
# Gauge transformations in a principal bundle atlas

A family of chartwise multipliers satisfying the overlap relation gives
a map of the total space. In any chart its expression uses the multiplier
of that chart, so continuity follows from local continuity alone.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.Cocycle

open Set Filter
open scoped Topology

variable {ι M G : Type*} [Group G] [TopologicalSpace M] [TopologicalSpace G] [ContinuousMul G]
  {U : ι → Set M} (cocycle : Cocycle U G) (ho : ∀ i, IsOpen (U i)) (base : M → ι)
  (hb : ∀ x, x ∈ U (base x)) (hc : ∀ i j, ContinuousOn (cocycle.transition i j) (U i ∩ U j))
  (u : ι → M → G)

local notation "bundleCore" => cocycle.core ho base hb hc
local notation "bundleAction" => cocycle.act ho base hb hc

/-- Left multiplication on a fiber in the selected chart. -/
def gauge (p : (bundleCore).TotalSpace) : (bundleCore).TotalSpace :=
  ⟨p.proj, u (base p.proj) p.proj * (show G from p.snd)⟩

local notation "gauge" => cocycle.gauge ho base hb hc u

theorem gauge_proj (p : (bundleCore).TotalSpace) : (bundleCore).proj (gauge p) = (bundleCore).proj p := rfl

theorem gauge_act (p : (bundleCore).TotalSpace) (g : G) : gauge (bundleAction p g) = bundleAction (gauge p) g :=
  congrArg (fun w : G => (⟨p.proj, w⟩ : (bundleCore).TotalSpace))
    (mul_assoc (u (base p.proj) p.proj) (show G from p.snd) g).symm

theorem gauge_twice (u' : ι → M → G) (h : ∀ i x, x ∈ U i → u' i x * u i x = 1)
    (p : (bundleCore).TotalSpace) : cocycle.gauge ho base hb hc u' (gauge p) = p := by
  obtain ⟨x, g⟩ := p
  change (⟨x, u' (base x) x * (u (base x) x * (show G from g))⟩ : (bundleCore).TotalSpace) = ⟨x, g⟩
  rw [← mul_assoc, h (base x) x (hb x), one_mul]

theorem localTriv_gauge (huv : ∀ i j x, x ∈ U i ∩ U j →
    cocycle.transition i j x * u i x = u j x * cocycle.transition i j x)
    (i : ι) (p : (bundleCore).TotalSpace) (hp : p.proj ∈ U i) :
    (bundleCore).localTriv i (gauge p) = (p.proj, u i p.proj * ((bundleCore).localTriv i p).2) := by
  refine Prod.ext rfl ?_
  change cocycle.transition (base p.proj) i p.proj * (u (base p.proj) p.proj * (show G from p.snd)) =
    u i p.proj * (cocycle.transition (base p.proj) i p.proj * (show G from p.snd))
  rw [← mul_assoc, huv (base p.proj) i p.proj ⟨hb _, hp⟩, mul_assoc]

theorem continuous_gauge (hu : ∀ i, ContinuousOn (u i) (U i))
    (huv : ∀ i j x, x ∈ U i ∩ U j → cocycle.transition i j x * u i x = u j x * cocycle.transition i j x) :
    Continuous (gauge) := by
  refine continuous_iff_continuousAt.mpr (fun p => ?_)
  have h := (FiberBundle.continuousAt_totalSpace G (id : (bundleCore).TotalSpace → (bundleCore).TotalSpace)
    (x₀ := p)).mp continuousAt_id
  refine (FiberBundle.continuousAt_totalSpace G _).mpr ⟨h.1, ?_⟩
  let i := base p.proj
  have hU : U i ∈ 𝓝 p.proj := (ho i).mem_nhds (hb p.proj)
  have hv : ContinuousAt (fun q : (bundleCore).TotalSpace => u i q.proj) p :=
    ((hu i).continuousAt hU).comp h.1
  have hw : ContinuousAt (fun q : (bundleCore).TotalSpace => ((bundleCore).localTriv i q).2) p := h.2
  change ContinuousAt (fun q : (bundleCore).TotalSpace => ((bundleCore).localTriv i (gauge q)).2) p
  refine (hv.mul hw).congr_of_eventuallyEq ?_
  filter_upwards [h.1.preimage_mem_nhds hU] with q hq
  exact congrArg Prod.snd (cocycle.localTriv_gauge ho base hb hc u huv i q hq)

end Wormholes.PinPlus.Cocycle
