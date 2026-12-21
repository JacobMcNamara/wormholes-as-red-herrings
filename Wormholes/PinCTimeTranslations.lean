module

public import Wormholes.PinCTimeReflection

/-!
# Partial translations of the original Pinᶜ tube

Translation by s is defined on the open set where the shifted time
is in the strip. Its inverse is translation by -s. The slice coordinate
in the parallel transport trivialization stays fixed.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Tube

open Set Filter

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace] {b : ℝ} {cover : ChartIndex → Set M}
  (c : Tube V VectorSpace cover b) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

local notation "TotalSpace" => FiberBundleCore.TotalSpace (c.core base hb)
local notation "productCoordinates" => c.toProduct base hb
def shiftTime (s : ℝ) (p : TotalSpace) := p.proj.1.val + s

local notation "shiftTime" => c.shiftTime base hb
local notation "W" => (fun s : ℝ => (shiftTime s) ⁻¹' Ioo (-b) b)
local notation "parallelTransport" => (fun (s : ℝ) (p : TotalSpace) => c.parallelTransportTo base hb p (realTime c.width (shiftTime s p)))

theorem continuous_shiftTime (s : ℝ) : Continuous (shiftTime s) :=
  (continuous_subtype_val.comp (c.core base hb).continuous_proj.fst).add continuous_const

private theorem continuousOn_shiftMap (s : ℝ) : ContinuousOn (parallelTransport s) (W s) := by
  intro p hp
  have h : ContinuousAt (realTime c.width) (shiftTime s p) :=
    tendsto_subtype_rng.mpr (realTime_deriv c.width hp).continuousAt
  exact ((c.continuous_parallelTransportTo base hb).continuousAt.comp
    (continuousAt_id.prodMk_nhds (h.comp (c.continuous_shiftTime base hb s).continuousAt))).continuousWithinAt

private theorem shiftTime_cancel (s t : ℝ) (h : s + t = 0) (p : TotalSpace) (hp : p ∈ W s) :
    shiftTime t (parallelTransport s p) = p.proj.1.val := by
  change (realTime c.width (p.proj.1.val + s)).val + t = p.proj.1.val
  change p.proj.1.val + s ∈ Ioo (-b) b at hp
  rw [realTime, dite_eq_left hp]
  exact (add_assoc _ _ _).trans (by rw [h, add_zero])

private theorem shiftMap_cancel (s t : ℝ) (h : s + t = 0) (p : TotalSpace) (hp : p ∈ W s) :
    parallelTransport t (parallelTransport s p) = p := by
  have he := c.shiftTime_cancel base hb s t h p hp
  change c.parallelTransportTo base hb (parallelTransport s p) (realTime c.width (shiftTime t (parallelTransport s p))) = p
  rw [he, realTime_val]
  exact (c.parallelTransportTo_trans base hb p _ _).trans (c.parallelTransportTo_self base hb p)

/-- Time translation on its full domain inside the open strip. -/
def shift (s : ℝ) : OpenPartialHomeomorph (TotalSpace) (TotalSpace) where
  toFun := parallelTransport s
  invFun := parallelTransport (-s)
  source := W s
  target := W (-s)
  map_source' p hp := by
    change shiftTime (-s) (parallelTransport s p) ∈ Ioo (-b) b
    rw [c.shiftTime_cancel base hb s (-s) (add_neg_cancel s) p hp]
    exact p.proj.1.property
  map_target' p hp := by
    change shiftTime s (parallelTransport (-s) p) ∈ Ioo (-b) b
    rw [c.shiftTime_cancel base hb (-s) s (neg_add_cancel s) p hp]
    exact p.proj.1.property
  left_inv' := by exact c.shiftMap_cancel base hb s (-s) (add_neg_cancel s)
  right_inv' := by exact c.shiftMap_cancel base hb (-s) s (neg_add_cancel s)
  open_source := isOpen_Ioo.preimage (c.continuous_shiftTime base hb s)
  open_target := isOpen_Ioo.preimage (c.continuous_shiftTime base hb (-s))
  continuousOn_toFun := by exact c.continuousOn_shiftMap base hb s
  continuousOn_invFun := by exact c.continuousOn_shiftMap base hb (-s)

local notation "τ" => c.shift base hb

theorem shift_apply (s : ℝ) (p : TotalSpace) :
    τ s p = c.parallelTransportTo base hb p (realTime c.width (p.proj.1.val + s)) := rfl

theorem shift_source (s : ℝ) (p : TotalSpace) :
    p ∈ (τ s).source ↔ p.proj.1.val + s ∈ Ioo (-b) b := Iff.rfl

theorem shift_target (s : ℝ) (p : TotalSpace) :
    p ∈ (τ s).target ↔ p.proj.1.val + (-s) ∈ Ioo (-b) b := Iff.rfl

theorem shift_symm (s : ℝ) : (τ s).symm = τ (-s) := by
  apply OpenPartialHomeomorph.ext
  · exact fun _ => rfl
  · intro p
    change τ s p = τ (- -s) p
    rw [neg_neg]
  · rfl

theorem toProduct_shift (s : ℝ) (p : TotalSpace) :
    productCoordinates (τ s p) = (realTime c.width (p.proj.1.val + s), (productCoordinates p).2) :=
  c.toProduct_parallelTransportTo base hb p _

theorem shift_time (s : ℝ) (p : TotalSpace) (hp : p ∈ (τ s).source) :
    (τ s p).proj.1.val = p.proj.1.val + s := by
  rw [shift_apply, parallelTransportTo_proj]
  exact congrArg Subtype.val (realTime_val c.width ⟨_, hp⟩)

theorem shift_space (s : ℝ) (p : TotalSpace) : (τ s p).proj.2 = p.proj.2 := rfl

theorem shift_zero_apply (p : TotalSpace) : τ 0 p = p := by
  rw [shift_apply, add_zero, realTime_val, parallelTransportTo_self]

theorem shift_zero : τ 0 = OpenPartialHomeomorph.refl (TotalSpace) := by
  apply OpenPartialHomeomorph.ext
  · exact c.shift_zero_apply base hb
  · rw [shift_symm, neg_zero]
    exact c.shift_zero_apply base hb
  · exact eq_univ_of_forall fun p => (c.shift_source base hb 0 p).mpr
      (by rw [add_zero]; exact p.proj.1.property)

theorem shift_add_source (s t : ℝ) (p : TotalSpace) (hs : p ∈ (τ s).source) :
    τ s p ∈ (τ t).source ↔ p ∈ (τ (s + t)).source := by
  rw [shift_source, shift_source, shift_time _ _ _ _ _ hs, add_assoc]

theorem shift_add (s t : ℝ) (p : TotalSpace) (hs : p ∈ (τ s).source) (ht : τ s p ∈ (τ t).source) :
    τ t (τ s p) = τ (s + t) p := by
  apply (productCoordinates).injective
  refine Prod.ext ?_ ?_
  · apply Subtype.ext
    change (τ t (τ s p)).proj.1.val = (τ (s + t) p).proj.1.val
    rw [shift_time _ _ _ _ _ ht, shift_time _ _ _ _ _ hs,
      shift_time _ _ _ _ _ ((c.shift_add_source base hb s t p hs).mp ht), add_assoc]
  · rw [toProduct_shift, toProduct_shift, toProduct_shift]

theorem shift_act (s : ℝ) (p : TotalSpace) (g : pinC V) :
    τ s (c.act base hb p g) = c.act base hb (τ s p) g :=
  c.parallelTransportTo_act base hb p _ g

theorem shift_act_source (s : ℝ) (p : TotalSpace) (g : pinC V) :
    c.act base hb p g ∈ (τ s).source ↔ p ∈ (τ s).source := Iff.rfl

variable {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ E' H} [ChartedSpace H M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (c.slice.map (frame V)) DetLine) (unitNormal : UnitNormal smoothModel
    (c.slice.map (frame V)))

local notation "reflectionMap" => c.reflect base hb unitVector hd hL unitDet unitNormal

theorem reflect_shift_source (s : ℝ) (p : TotalSpace) :
    reflectionMap p ∈ (τ (-s)).source ↔ p ∈ (τ s).source := by
  rw [shift_source, shift_source, reflect_time, negateTime_val, ← neg_add,
    mem_Ioo, mem_Ioo, ← abs_lt, ← abs_lt, abs_neg]

theorem reflect_shift (s : ℝ) (p : TotalSpace) (hp : p ∈ (τ s).source) :
    reflectionMap (τ s p) = τ (-s) (reflectionMap p) := by
  have hr := (c.reflect_shift_source base hb unitVector hd hL unitDet unitNormal s p).mpr hp
  apply (productCoordinates).injective
  refine Prod.ext ?_ ?_
  · apply Subtype.ext
    change (reflectionMap (τ s p)).proj.1.val = (τ (-s) (reflectionMap p)).proj.1.val
    rw [reflect_time, negateTime_val, shift_time _ _ _ _ _ hp, shift_time _ _ _ _ _ hr,
      reflect_time, negateTime_val, neg_add]
  · rw [toProduct_reflect, toProduct_shift, toProduct_shift, toProduct_reflect]

end Wormholes.PinPlus.PinC.Tube
