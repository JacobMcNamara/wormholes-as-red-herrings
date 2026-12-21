module

public import Wormholes.PinPlusPrincipal

/-!
# Pulling a principal atlas back over a product

The transitions ignore the extra parameter. The identification of
the total spaces is continuous in both directions in the bundle charts
and intertwines right multiplication on the fibers.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.Cocycle

variable {ChartIndex M G : Type*} [Group G] {cover : ChartIndex → Set M} (cocycle : Cocycle cover G)

/-- Pull the atlas back along the projection to the spatial factor. -/
def product (I : Type*) : Cocycle (fun i => (Prod.snd : I × M → M) ⁻¹' cover i) G where
  get i j x hx := cocycle.get i j x.2 hx
  self i x hx := cocycle.self i x.2 hx
  comp i j k x hi hj hk := cocycle.comp i j k x.2 hi hj hk

theorem product_transition (I : Type*) (i j : ChartIndex) (x : I × M) :
    (cocycle.product I).transition i j x = cocycle.transition i j x.2 := rfl

variable [TopologicalSpace M] [TopologicalSpace G]
  (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (ha : ∀ i j, ContinuousOn (cocycle.transition i j) (cover i ∩ cover j))
  (I : Type*) [TopologicalSpace I]

include ha in
theorem continuous_product (i j : ChartIndex) :
    ContinuousOn ((cocycle.product I).transition i j)
      ((Prod.snd : I × M → M) ⁻¹' cover i ∩ Prod.snd ⁻¹' cover j) :=
  (ha i j).comp continuous_snd.continuousOn (fun _ hx => hx)

variable [ContinuousMul G]

abbrev productCore : FiberBundleCore ChartIndex (I × M) G :=
  (cocycle.product I).core (fun i => (ho i).preimage continuous_snd) (base ∘ Prod.snd)
    (fun x => hb x.2) (cocycle.continuous_product ha I)

abbrev productAct :=
  (cocycle.product I).act (fun i => (ho i).preimage continuous_snd) (base ∘ Prod.snd)
    (fun x => hb x.2) (cocycle.continuous_product ha I)

local notation "bundleCore" => cocycle.core ho base hb ha
local notation "productCore" => cocycle.productCore ho base hb ha I

/-- Pullback of the principal bundle over a product, in its original
charts. No continuity of the selected index is required. -/
def productEquiv : (productCore).TotalSpace ≃ₜ I × (bundleCore).TotalSpace where
  toFun p := (p.proj.1, ⟨p.proj.2, p.snd⟩)
  invFun y := ⟨(y.1, y.2.proj), y.2.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have h := (FiberBundle.continuousAt_totalSpace G (id : (productCore).TotalSpace → (productCore).TotalSpace)
      (x₀ := p)).mp continuousAt_id
    exact h.1.fst.prodMk ((FiberBundle.continuousAt_totalSpace G _).mpr ⟨h.1.snd, h.2⟩)
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have h := (FiberBundle.continuousAt_totalSpace G
      (Prod.snd : I × (bundleCore).TotalSpace → (bundleCore).TotalSpace) (x₀ := p)).mp continuous_snd.continuousAt
    exact (FiberBundle.continuousAt_totalSpace G _).mpr
      ⟨continuous_fst.continuousAt.prodMk h.1, h.2⟩

local notation "e" => cocycle.productEquiv ho base hb ha I

theorem productEquiv_apply (p : (productCore).TotalSpace) :
    e p = (p.proj.1, ⟨p.proj.2, p.snd⟩) := rfl

theorem productEquiv_symm_apply (y : I × (bundleCore).TotalSpace) :
    (e).symm y = ⟨(y.1, y.2.proj), y.2.snd⟩ := rfl

theorem productEquiv_proj (p : (productCore).TotalSpace) :
    ((e p).1, (e p).2.proj) = p.proj := rfl

theorem productEquiv_act (p : (productCore).TotalSpace) (g : G) :
    e (cocycle.productAct ho base hb ha I p g) = ((e p).1, cocycle.act ho base hb ha (e p).2 g) := rfl

end Wormholes.PinPlus.Cocycle
