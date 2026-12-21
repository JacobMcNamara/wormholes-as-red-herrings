module

public import Wormholes.SmoothFamilyCover
public import Wormholes.SmoothFamilyTest
public import Wormholes.SmoothFrameLoop

/-!
# Clopen section tests without local connectivity of the parameter
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable
variable {T E : Type*} [TopologicalSpace T] [TopologicalSpace E] [MulAction FrameLifts E]
    {p : E → T × M} (hp : IsQuotientCoveringMap p FrameLifts) [T2Space M] {B : Set M}

include hp

theorem clopen_loop_sections {S : Set M} (hl : Loop B S) :
    IsClopen {t | HasSection (slice p t) S} := by
  obtain ⟨a,b,hab,hba,hi,rfl,_⟩ := hl
  let γ := a.loopPath b hab hba
  apply Family.clopen_test hp.isCoveringMap hp.toIsQuotientMap.surjective γ
  intro t s hs Γ h₀ hΓ
  let := sliceAction hp t
  have hq := slice_cover hp t
  let s' : slice p t ⁻¹' {a.left} := ⟨⟨s,congrArg Prod.fst hs⟩,congrArg Prod.snd hs⟩
  let Γ' : C(unitInterval,{z : E // (p z).1 = t}) :=
    ⟨fun u => ⟨Γ u,congrArg Prod.fst (hΓ u)⟩,Γ.continuous.subtype_mk _⟩
  have hc : slice p t ∘ Γ' = γ := funext fun u => congrArg Prod.snd (hΓ u)
  have hz : Γ' 0 = s'.val := Subtype.ext h₀
  rw [mem_ofPred_eq,← a.frameTransport_loop_eq_one_iff hq b hab hba hi s',
    frameTransport_eq_iff,inv_one,frameRelabel_one]
  have he := hq.isCoveringMap.monodromy_eq_apply_one hc hz
  constructor
  · intro h
    exact congrArg Subtype.val (he.symm.trans (congrArg Subtype.val h))
  · intro h
    exact Subtype.ext (he.trans (Subtype.ext h))

theorem locallyConstant_codes (h : Classified B) [Finite (ClosedPart B)] :
    IsLocallyConstant (fun t => closedCodes B (slice p t)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  have he : ∀ᶠ u in 𝓝 t, ∀ c : ClosedPart B,
      HasSection (slice p t) c.points ↔ HasSection (slice p u) c.points := by
    apply Filter.eventually_all.mpr
    intro c
    have hj := clopen_loop_sections hp (c.is_loop h)
    by_cases hc : HasSection (slice p t) c.points
    · filter_upwards [hj.isOpen.mem_nhds hc] with u hu
      exact iff_of_true hc hu
    · filter_upwards [hj.isClosed.isOpen_compl.mem_nhds hc] with u hu
      exact iff_of_false hc hu
  filter_upwards [he] with u hu
  exact closedCodes_congr (Equiv.refl _) hu

theorem locallyConstant_closedValue [Finite (ConnectedComponents M)] (h : Classified (∅ : Set M)) :
    IsLocallyConstant (fun t => closedValue (slice p t)) := by
  exact (locallyConstant_codes hp h).comp PinPair.Circles.ζ

theorem continuous_closed_family [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) 1 M] [CompactSpace M] (h : (𝓡∂ 1).boundary M = ∅) :
    letI := finite_connectedComponents M
    Continuous (fun t => closedValue (slice p t)) := by
  let := finite_connectedComponents M
  exact (locallyConstant_closedValue hp (h ▸ classified M)).continuous

end Wormholes.SmoothOne
