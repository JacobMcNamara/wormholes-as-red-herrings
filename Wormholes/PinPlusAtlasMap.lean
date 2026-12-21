module

public import Wormholes.PinPlusPrincipal

/-!
# Maps of principal bundles over different covers

A local multiplier is given for each source chart and each target
chart above its image. Compatibility with both sets of transitions
determines an equivariant map of total spaces. Its continuity follows
from continuity on the intersections with the target chart preimages.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.Cocycle

open Set Filter
open scoped Topology

variable {ChartIndex K M N G : Type*} [Group G] {cover : ChartIndex → Set M} {W : K → Set N}

structure AtlasMap (cocycle₁ : Cocycle cover G) (cocycle₂ : Cocycle W G) (f : M → N) where
  change : ChartIndex → K → M → G
  compat : ∀ i j k l x, x ∈ cover i → x ∈ cover j → f x ∈ W k → f x ∈ W l →
    cocycle₂.transition k l (f x) * change i k x = change j l x * cocycle₁.transition i j x

namespace AtlasMap

variable [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace G] [ContinuousMul G]
  {cocycle₁ : Cocycle cover G} {cocycle₂ : Cocycle W G} {f : M → N} (d : AtlasMap cocycle₁ cocycle₂ f)
  (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (ha : ∀ i j, ContinuousOn (cocycle₁.transition i j) (cover i ∩ cover j))
  (ho' : ∀ k, IsOpen (W k)) (base' : N → K) (hb' : ∀ y, y ∈ W (base' y))
  (hc : ∀ k l, ContinuousOn (cocycle₂.transition k l) (W k ∩ W l))

local notation "bundleCore₁" => cocycle₁.core ho base hb ha
local notation "bundleCore₂" => cocycle₂.core ho' base' hb' hc

def bundleMap (p : (bundleCore₁).TotalSpace) : (bundleCore₂).TotalSpace :=
  ⟨f p.proj, d.change (base p.proj) (base' (f p.proj)) p.proj * (show G from p.snd)⟩

local notation "bundleMap" => d.bundleMap ho base hb ha ho' base' hb' hc

theorem bundleMap_proj (p : (bundleCore₁).TotalSpace) : (bundleMap p).proj = f p.proj := rfl

theorem bundleMap_local (i : ChartIndex) (k : K) (p : (bundleCore₁).TotalSpace)
    (hi : p.proj ∈ cover i) (hk : f p.proj ∈ W k) :
    (bundleCore₂).localTriv k (bundleMap p) = (f p.proj, d.change i k p.proj * ((bundleCore₁).localTriv i p).2) := by
  refine Prod.ext rfl ?_
  change cocycle₂.transition (base' (f p.proj)) k (f p.proj) *
      (d.change (base p.proj) (base' (f p.proj)) p.proj * (show G from p.snd)) =
    d.change i k p.proj * (cocycle₁.transition (base p.proj) i p.proj * (show G from p.snd))
  rw [← mul_assoc, d.compat _ i _ k p.proj (hb _) hi (hb' _) hk, mul_assoc]

theorem bundleMap_act (p : (bundleCore₁).TotalSpace) (g : G) :
    bundleMap (cocycle₁.act ho base hb ha p g) = cocycle₂.act ho' base' hb' hc (bundleMap p) g :=
  congrArg (fun v : G => (⟨f p.proj, v⟩ : (bundleCore₂).TotalSpace))
    (mul_assoc (d.change (base p.proj) (base' (f p.proj)) p.proj) (show G from p.snd) g).symm

theorem continuous_bundleMap (hf : Continuous f)
    (hu : ∀ i k, ContinuousOn (d.change i k) (cover i ∩ f ⁻¹' W k)) : Continuous (bundleMap) := by
  refine continuous_iff_continuousAt.mpr (fun p => ?_)
  have h := (FiberBundle.continuousAt_totalSpace G (id : (bundleCore₁).TotalSpace → (bundleCore₁).TotalSpace)
    (x₀ := p)).mp continuousAt_id
  have hπ : ContinuousAt (fun q : (bundleCore₁).TotalSpace => q.proj) p := h.1
  refine (FiberBundle.continuousAt_totalSpace G _).mpr ⟨hf.continuousAt.comp hπ, ?_⟩
  let i := base p.proj
  let k := base' (f p.proj)
  have hU : cover i ∩ f ⁻¹' W k ∈ 𝓝 p.proj :=
    ((ho i).inter ((ho' k).preimage hf)).mem_nhds ⟨hb _, hb' _⟩
  have hv : ContinuousAt (fun q : (bundleCore₁).TotalSpace => d.change i k q.proj) p :=
    ((hu i k).continuousAt hU).comp hπ
  have hw : ContinuousAt (fun q : (bundleCore₁).TotalSpace => ((bundleCore₁).localTriv i q).2) p := h.2
  change ContinuousAt (fun q : (bundleCore₁).TotalSpace => ((bundleCore₂).localTriv k (bundleMap q)).2) p
  refine (hv.mul hw).congr_of_eventuallyEq ?_
  filter_upwards [hπ.preimage_mem_nhds hU] with q hq
  exact congrArg Prod.snd (d.bundleMap_local ho base hb ha ho' base' hb' hc i k q hq.1 hq.2)

end AtlasMap

end Wormholes.PinPlus.Cocycle
