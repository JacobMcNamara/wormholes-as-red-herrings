module

public import Wormholes.PinPlusPrincipal

/-!
# Bundle maps induced by group homomorphisms

When the cocycles correspond, the map between total spaces has local
expression `id × f`. This gives continuity and openness separately from
the corresponding properties of the group homomorphism.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.Cocycle

open Set

variable {ι M G K : Type*} [Group G] [Group K] [TopologicalSpace M]
  [TopologicalSpace G] [TopologicalSpace K] [ContinuousMul G] [ContinuousMul K]
  {U : ι → Set M} (cocycle₁ : Cocycle U G) (cocycle₂ : Cocycle U K) (ho : ∀ i, IsOpen (U i))
  (base : M → ι) (hb : ∀ x, x ∈ U (base x))
  (ha : ∀ i j, ContinuousOn (cocycle₁.transition i j) (U i ∩ U j))
  (hb' : ∀ i j, ContinuousOn (cocycle₂.transition i j) (U i ∩ U j))
  (f : G →* K)

local notation "bundleCore₁" => cocycle₁.core ho base hb ha
local notation "bundleCore₂" => cocycle₂.core ho base hb hb'

/-- Apply the homomorphism to the fiber coordinate in the selected chart. -/
def bundleMap (p : (bundleCore₁).TotalSpace) : (bundleCore₂).TotalSpace :=
  ⟨p.proj, f (show G from p.snd)⟩

local notation "F" => cocycle₁.bundleMap cocycle₂ ho base hb ha hb' f

theorem bundleMap_proj (p : (bundleCore₁).TotalSpace) : (bundleCore₂).proj (F p) = (bundleCore₁).proj p := rfl

theorem bundleMap_act (p : (bundleCore₁).TotalSpace) (g : G) :
    F (cocycle₁.act ho base hb ha p g) = cocycle₂.act ho base hb hb' (F p) (f g) :=
  congrArg (fun w : K => (⟨p.proj, w⟩ : (bundleCore₂).TotalSpace)) (map_mul f (show G from p.snd) g)

theorem surjective_bundleMap (hf : Function.Surjective f) : Function.Surjective (F) := by
  rintro ⟨x, y⟩
  obtain ⟨g, hg⟩ := hf (show K from y)
  exact ⟨⟨x, g⟩, congrArg (fun w : K => (⟨x, w⟩ : (bundleCore₂).TotalSpace)) hg⟩

variable (he : cocycle₁.map f = cocycle₂)
include he

theorem localTriv_bundleMap (i : ι) (p : (bundleCore₁).TotalSpace) :
    (bundleCore₂).localTriv i (F p) = Prod.map id f ((bundleCore₁).localTriv i p) := by
  refine Prod.ext rfl ?_
  change cocycle₂.transition (base p.proj) i p.proj * f (show G from p.snd) =
    f (cocycle₁.transition (base p.proj) i p.proj * (show G from p.snd))
  rw [map_mul, ← he, transition_map]

theorem continuous_bundleMap (hf : Continuous f) : Continuous (F) := by
  refine continuous_iff_continuousAt.mpr (fun p => ?_)
  have h := (FiberBundle.continuousAt_totalSpace G (id : (bundleCore₁).TotalSpace → (bundleCore₁).TotalSpace)
    (x₀ := p)).mp continuousAt_id
  refine (FiberBundle.continuousAt_totalSpace K _).mpr ⟨h.1, ?_⟩
  change ContinuousAt (fun q : (bundleCore₁).TotalSpace =>
    ((bundleCore₂).localTriv (base p.proj) (F q)).2) p
  simp only [localTriv_bundleMap cocycle₁ cocycle₂ ho base hb ha hb' f he]
  exact hf.continuousAt.comp h.2

theorem isOpenMap_bundleMap (hf : IsOpenMap f) : IsOpenMap (F) := by
  intro s hs
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨p, hp, rfl⟩
  let i := base p.proj
  let e := ((bundleCore₁).localTriv i).toOpenPartialHomeomorph
  let d := ((bundleCore₂).localTriv i).toOpenPartialHomeomorph
  refine ⟨F '' (e.source ∩ s), image_mono inter_subset_right, ?_, ⟨p, ⟨hb _, hp⟩, rfl⟩⟩
  have he' : F '' (e.source ∩ s) ⊆ d.source := by
    rintro _ ⟨q, hq, rfl⟩
    exact hq.1
  apply (d.isOpen_image_iff_of_subset_source he').mp
  have hd : d ∘ (F) = (Prod.map id f) ∘ e :=
    funext (localTriv_bundleMap cocycle₁ cocycle₂ ho base hb ha hb' f he i)
  rw [← image_comp, hd, image_comp]
  exact (IsOpenMap.id.prodMap hf) _ (e.isOpen_image_source_inter hs)

end Wormholes.PinPlus.Cocycle
