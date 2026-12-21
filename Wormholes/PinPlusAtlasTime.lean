module

public import Wormholes.PinPlusProductAtlas
public import Wormholes.PinPlusGaugeEquiv

/-!
# Comparing a bundle over a tube with a fixed time slice

An intertwining gauge converts the transitions to the pullback of
their restriction at one time. The resulting product identification
is equivariant and restricts to the identity for a normalized gauge.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.Cocycle

variable {I M ChartIndex G : Type*} [Group G] {cover : ChartIndex → Set M}
  (cocycle : Cocycle (fun i => (Prod.snd : I × M → M) ⁻¹' cover i) G)
  (t₀ : I)

/-- Restrict the transition functions to a single time. -/
def atTime : Cocycle cover G where
  get i j x hx := cocycle.get i j (t₀, x) hx
  self i x hx := cocycle.self i (t₀, x) hx
  comp i j k x hi hj hk := cocycle.comp i j k (t₀, x) hi hj hk

theorem atTime_transition (i j : ChartIndex) (x : M) :
    (cocycle.atTime t₀).transition i j x = cocycle.transition i j (t₀, x) := rfl

variable [TopologicalSpace I] [TopologicalSpace M] [TopologicalSpace G]
  (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (ha : ∀ i j, ContinuousOn (cocycle.transition i j) (Prod.snd ⁻¹' cover i ∩ Prod.snd ⁻¹' cover j))

include ha in
theorem continuous_atTime (i j : ChartIndex) :
    ContinuousOn ((cocycle.atTime t₀).transition i j) (cover i ∩ cover j) :=
  (ha i j).comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => hx)

variable [ContinuousMul G]

abbrev tubeCore : FiberBundleCore ChartIndex (I × M) G :=
  cocycle.core (fun i => (ho i).preimage continuous_snd) (base ∘ Prod.snd) (fun p => hb p.2) ha

abbrev sliceCore : FiberBundleCore ChartIndex M G :=
  (cocycle.atTime t₀).core ho base hb (cocycle.continuous_atTime t₀ ha)

abbrev tubeAct :=
  cocycle.act (fun i => (ho i).preimage continuous_snd) (base ∘ Prod.snd) (fun p => hb p.2) ha

abbrev sliceAct :=
  (cocycle.atTime t₀).act ho base hb (cocycle.continuous_atTime t₀ ha)

variable [ContinuousInv G]
  (u : ChartIndex → I × M → G)
  (hu : ∀ i, ContinuousOn (u i) (Prod.snd ⁻¹' cover i))
  (he : ∀ i j (p : I × M), p.2 ∈ cover i ∩ cover j →
    cocycle.transition i j (t₀, p.2) * u i p = u j p * cocycle.transition i j p)

local notation "tubeCore" => cocycle.tubeCore ho base hb ha
local notation "sliceCore" => cocycle.sliceCore t₀ ho base hb ha
local notation "P" => product (cocycle.atTime t₀) I
local notation "hp" => continuous_product (cocycle.atTime t₀) (cocycle.continuous_atTime t₀ ha) I

/-- Identify the total space with time times the bundle of the slice. -/
def tubeEquiv : (tubeCore).TotalSpace ≃ₜ I × (sliceCore).TotalSpace :=
  (cocycle.gaugeEquiv P (fun i => (ho i).preimage continuous_snd) (base ∘ Prod.snd)
    (fun p => hb p.2) ha hp u hu he).trans
      ((cocycle.atTime t₀).productEquiv ho base hb (cocycle.continuous_atTime t₀ ha) I)

local notation "e" => cocycle.tubeEquiv t₀ ho base hb ha u hu he

theorem tubeEquiv_apply (p : (tubeCore).TotalSpace) :
    e p = (p.proj.1, ⟨p.proj.2, u (base p.proj.2) p.proj * (show G from p.snd)⟩) := rfl

theorem tubeEquiv_symm_apply (y : I × (sliceCore).TotalSpace) :
    (e).symm y =
      ⟨(y.1, y.2.proj), (u (base y.2.proj) (y.1, y.2.proj))⁻¹ * (show G from y.2.snd)⟩ := rfl

theorem tubeEquiv_proj (p : (tubeCore).TotalSpace) : ((e p).1, (e p).2.proj) = p.proj := rfl

theorem localTriv_tubeEquiv (i : ChartIndex) (p : (tubeCore).TotalSpace) (h : p.proj.2 ∈ cover i) :
    (sliceCore).localTriv i (e p).2 = (p.proj.2, u i p.proj * ((tubeCore).localTriv i p).2) := by
  refine Prod.ext rfl ?_
  exact congrArg (Prod.snd : (I × M) × G → G)
    (cocycle.localTriv_gaugeEquiv P (fun j => (ho j).preimage continuous_snd) (base ∘ Prod.snd)
      (fun x => hb x.2) ha hp u hu he i p h)

theorem tubeEquiv_act (p : (tubeCore).TotalSpace) (g : G) :
    e (cocycle.tubeAct ho base hb ha p g) = ((e p).1, cocycle.sliceAct t₀ ho base hb ha (e p).2 g) :=
  congrArg ((cocycle.atTime t₀).productEquiv ho base hb (cocycle.continuous_atTime t₀ ha) I)
    (cocycle.gaugeEquiv_act P (fun i => (ho i).preimage continuous_snd) (base ∘ Prod.snd)
      (fun x => hb x.2) ha hp u hu he p g)

theorem tubeEquiv_atTime (h₀ : ∀ i x, x ∈ cover i → u i (t₀, x) = 1) (x : M) (g : G) :
    e ⟨(t₀, x), g⟩ = (t₀, ⟨x, g⟩) := by
  change (t₀, (⟨x, u (base x) (t₀, x) * g⟩ : (sliceCore).TotalSpace)) = _
  rw [h₀ (base x) x (hb x), one_mul]

end Wormholes.PinPlus.Cocycle
