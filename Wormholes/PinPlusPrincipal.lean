module

public import Wormholes.PinPlusCocycle

/-!
# Principal right action on the bundle of a group cocycle

Transitions multiply on the left, so each local trivialization
intertwines the right action with right multiplication in the group.
This proves joint continuity without assuming that the selected chart
index varies continuously.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.Cocycle

open Set

variable {ι M G : Type*} [Group G] [TopologicalSpace M] [TopologicalSpace G] [ContinuousMul G]
  {U : ι → Set M} (cocycle : Cocycle U G) (ho : ∀ i, IsOpen (U i)) (base : M → ι)
  (hb : ∀ x, x ∈ U (base x)) (hc : ∀ i j, ContinuousOn (cocycle.transition i j) (U i ∩ U j))

local notation "bundleCore" => cocycle.core ho base hb hc

/-- Right multiplication on the fiber in the selected chart. -/
def act (p : (bundleCore).TotalSpace) (g : G) : (bundleCore).TotalSpace :=
  ⟨p.proj, (show G from p.snd) * g⟩

local notation "bundleAction" => cocycle.act ho base hb hc

theorem act_proj (p : (bundleCore).TotalSpace) (g : G) :
    (bundleCore).proj (bundleAction p g) = (bundleCore).proj p := rfl

theorem act_one (p : (bundleCore).TotalSpace) : bundleAction p 1 = p := by
  unfold act
  rw [mul_one]

theorem act_mul (p : (bundleCore).TotalSpace) (g h : G) : bundleAction (bundleAction p g) h =
    bundleAction p (g * h) := by
  change (⟨p.proj, ((show G from p.snd) * g) * h⟩ : (bundleCore).TotalSpace) =
    ⟨p.proj, (show G from p.snd) * (g * h)⟩
  rw [mul_assoc]

theorem localTriv_act (i : ι) (p : (bundleCore).TotalSpace) (g : G) :
    (bundleCore).localTriv i (bundleAction p g) = (p.proj, ((bundleCore).localTriv i p).2 * g) := by
  exact Prod.ext rfl (mul_assoc (cocycle.transition (base p.proj) i p.proj)
    (show G from p.snd) g).symm

theorem continuous_act : Continuous (fun p : (bundleCore).TotalSpace × G => bundleAction p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr (fun p => ?_)
  have h := (FiberBundle.continuousAt_totalSpace G
    (Prod.fst : (bundleCore).TotalSpace × G → (bundleCore).TotalSpace) (x₀ := p)).mp continuous_fst.continuousAt
  refine (FiberBundle.continuousAt_totalSpace G _).mpr ⟨h.1, ?_⟩
  change ContinuousAt (fun q : (bundleCore).TotalSpace × G =>
    ((bundleCore).localTriv (base p.1.proj) (bundleAction q.1 q.2)).2) p
  simp only [localTriv_act]
  exact h.2.mul continuous_snd.continuousAt

theorem existsUnique_act (p q : (bundleCore).TotalSpace) (h : (bundleCore).proj p = (bundleCore).proj q) :
    ∃! g : G, bundleAction p g = q := by
  obtain ⟨x, u⟩ := p
  obtain ⟨y, v⟩ := q
  change x = y at h
  subst y
  change G at u v
  refine ⟨u⁻¹ * v, ?_, ?_⟩
  · exact congrArg (fun w : G => (⟨x, w⟩ : (bundleCore).TotalSpace)) (mul_inv_cancel_left u v)
  · intro g hg
    have he : u * g = v :=
      congrArg (fun p : (bundleCore).TotalSpace => (show G from p.snd)) hg
    rw [← he, inv_mul_cancel_left]

end Wormholes.PinPlus.Cocycle
