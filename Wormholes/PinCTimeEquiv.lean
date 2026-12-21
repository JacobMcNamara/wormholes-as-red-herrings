module

public import Wormholes.PinCTimeOverlap

/-!
# Parallel transport to a fixed time in a Pinᶜ bundle

Use parallel transport along the time coordinate to identify the
bundle with the product of the time interval and its restriction
to the initial slice. `parallelTransportTo` fixes the spatial point
and replaces the time coordinate by the specified t.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Tube

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M}
  (c : Tube V VectorSpace cover b) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

local notation "t₀" => zeroTime c.width

abbrev slice : Cocycle cover (pinC V) := c.atlas.atTime (t₀)

theorem sliceContinuous (i j : ChartIndex) :
    ContinuousOn (c.slice.transition i j) (cover i ∩ cover j) :=
  c.atlas.continuous_atTime (t₀) c.cont i j

abbrev core := c.atlas.tubeCore c.isOpen base hb c.cont
abbrev sliceCore := c.atlas.sliceCore (t₀) c.isOpen base hb c.cont
abbrev act := c.atlas.tubeAct c.isOpen base hb c.cont
abbrev sliceAct := c.atlas.sliceAct (t₀) c.isOpen base hb c.cont

local notation "collarCore" => c.core base hb
local notation "sliceCore" => c.sliceCore base hb

/-- The equivariant identification by the normalized connection multipliers. -/
def toProduct : (collarCore).TotalSpace ≃ₜ Times b × (sliceCore).TotalSpace :=
  c.atlas.tubeEquiv (t₀) c.isOpen base hb c.cont c.multiplier
    c.multiplier_continuous c.multiplier_overlap

local notation "productCoordinates" => c.toProduct base hb

theorem toProduct_local (i : ChartIndex) (p : (collarCore).TotalSpace) (hp : p.proj.2 ∈ cover i) :
    (sliceCore).localTriv i (productCoordinates p).2 =
      (p.proj.2, c.multiplier i p.proj * ((collarCore).localTriv i p).2) :=
  c.atlas.localTriv_tubeEquiv (t₀) c.isOpen base hb c.cont c.multiplier
    c.multiplier_continuous c.multiplier_overlap i p hp

theorem toProduct_start (x : M) (g : pinC V) :
    productCoordinates ⟨(t₀, x), g⟩ = (t₀, ⟨x, g⟩) :=
  c.atlas.tubeEquiv_atTime (t₀) c.isOpen base hb c.cont c.multiplier
    c.multiplier_continuous c.multiplier_overlap (fun i y _ => c.multiplier_start i y) x g

theorem toProduct_act (p : (collarCore).TotalSpace) (g : pinC V) :
    productCoordinates (c.act base hb p g) = ((productCoordinates p).1, c.sliceAct base hb
      (productCoordinates p).2 g) :=
  c.atlas.tubeEquiv_act (t₀) c.isOpen base hb c.cont c.multiplier
    c.multiplier_continuous c.multiplier_overlap p g

theorem toProduct_proj (p : (collarCore).TotalSpace) : ((productCoordinates p).1,
    (productCoordinates p).2.proj) = p.proj := rfl

/-- Transport to time `t` along the vertical line through the given point. -/
def parallelTransportTo (p : (collarCore).TotalSpace) (t : Times b) : (collarCore).TotalSpace :=
  (productCoordinates).symm (t, (productCoordinates p).2)

theorem continuous_parallelTransportTo :
    Continuous (fun y : (collarCore).TotalSpace × Times b => c.parallelTransportTo base hb y.1 y.2) :=
  (productCoordinates).symm.continuous.comp
    (continuous_snd.prodMk ((productCoordinates).continuous.comp continuous_fst).snd)

theorem toProduct_parallelTransportTo (p : (collarCore).TotalSpace) (t : Times b) :
    productCoordinates (c.parallelTransportTo base hb p t) = (t, (productCoordinates p).2) :=
  (productCoordinates).apply_symm_apply _

theorem parallelTransportTo_proj (p : (collarCore).TotalSpace) (t : Times b) :
    (c.parallelTransportTo base hb p t).proj = (t, p.proj.2) := rfl

theorem parallelTransportTo_self (p : (collarCore).TotalSpace) :
    c.parallelTransportTo base hb p p.proj.1 = p :=
  (productCoordinates).symm_apply_apply p

theorem parallelTransportTo_trans (p : (collarCore).TotalSpace) (s t : Times b) :
    c.parallelTransportTo base hb (c.parallelTransportTo base hb p s) t = c.parallelTransportTo base hb p t := by
  unfold parallelTransportTo
  rw [Homeomorph.apply_symm_apply]

theorem parallelTransportTo_act (p : (collarCore).TotalSpace) (t : Times b) (g : pinC V) :
    c.parallelTransportTo base hb (c.act base hb p g) t = c.act base hb (c.parallelTransportTo base hb p t)
      g := by
  apply (productCoordinates).injective
  rw [toProduct_parallelTransportTo, toProduct_act, toProduct_act, toProduct_parallelTransportTo]

theorem parallelTransportTo_local (i : ChartIndex) (p : (collarCore).TotalSpace) (t : Times b)
    (hp : p.proj.2 ∈ cover i) :
    (collarCore).localTriv i (c.parallelTransportTo base hb p t) =
      ((t, p.proj.2), (c.multiplier i (t, p.proj.2))⁻¹ *
        (c.multiplier i p.proj * ((collarCore).localTriv i p).2)) := by
  have h := c.toProduct_local base hb i (c.parallelTransportTo base hb p t) hp
  rw [toProduct_parallelTransportTo] at h
  refine Prod.ext rfl ?_
  change ((collarCore).localTriv i (c.parallelTransportTo base hb p t)).2 =
    (c.multiplier i (t, p.proj.2))⁻¹ * (c.multiplier i p.proj * ((collarCore).localTriv i p).2)
  rw [eq_inv_mul_iff_mul_eq]
  exact congrArg Prod.snd (h.symm.trans (c.toProduct_local base hb i p hp))

end Wormholes.PinPlus.PinC.Tube
