module

public import Wormholes.PinCTimeEquiv
public import Wormholes.PinCAction

/-!
# Reflection on a time-dependent Pinᶜ bundle

Transport to the central slice, apply ρ there, and transport
back at the opposite time. The equations for ρ and θ hold on the original
bundle, including its time-dependent transition functions.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Tube

variable {b : ℝ}

def negateTime (b : ℝ) : Times b ≃ₜ Times b where
  toFun t := ⟨-t.val, neg_lt_neg t.property.2, (neg_lt_neg t.property.1).trans_eq (neg_neg b)⟩
  invFun t := ⟨-t.val, neg_lt_neg t.property.2, (neg_lt_neg t.property.1).trans_eq (neg_neg b)⟩
  left_inv t := Subtype.ext (neg_neg t.val)
  right_inv t := Subtype.ext (neg_neg t.val)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

theorem negateTime_val (t : Times b) : (negateTime b t).val = -t.val := rfl

theorem negateTime_zero (h : 0 < b) : negateTime b (zeroTime h) = zeroTime h :=
  Subtype.ext neg_zero

theorem negateTime_square (t : Times b) : negateTime b (negateTime b t) = t :=
  (negateTime b).symm_apply_apply t

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {cover : ChartIndex → Set M}
  (c : Tube V VectorSpace cover b) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ E' H} [ChartedSpace H M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (c.slice.map (frame V)) DetLine) (unitNormal : UnitNormal smoothModel
    (c.slice.map (frame V)))

local notation "collarCore" => c.core base hb
local notation "sliceCore" => c.sliceCore base hb
local notation "productCoordinates" => c.toProduct base hb
local notation "bundleReflection" => bundleRho c.slice c.isOpen base hb c.sliceContinuous unitVector hd hL
  unitDet unitNormal

def reflect : (collarCore).TotalSpace ≃ₜ (collarCore).TotalSpace :=
  ((productCoordinates).trans ((negateTime b).prodCongr (bundleReflection))).trans (productCoordinates).symm

local notation "reflectionMap" => c.reflect base hb unitVector hd hL unitDet unitNormal

theorem toProduct_reflect (p : (collarCore).TotalSpace) :
    productCoordinates (reflectionMap p) = (negateTime b (productCoordinates p).1, bundleReflection
      (productCoordinates p).2) :=
  (productCoordinates).apply_symm_apply _

theorem reflect_proj (p : (collarCore).TotalSpace) :
    (reflectionMap p).proj = (negateTime b p.proj.1, p.proj.2) := rfl

theorem reflect_time (p : (collarCore).TotalSpace) : (reflectionMap p).proj.1 = negateTime b p.proj.1 := rfl

theorem reflect_space (p : (collarCore).TotalSpace) : (reflectionMap p).proj.2 = p.proj.2 := rfl

theorem reflect_act (p : (collarCore).TotalSpace) (g : pinC V) :
    reflectionMap (c.act base hb p g) = c.act base hb (reflectionMap p) g := by
  apply (productCoordinates).injective
  rw [toProduct_reflect, toProduct_act, toProduct_act, toProduct_reflect]
  exact Prod.ext rfl (bundleRho_act c.slice c.isOpen base hb c.sliceContinuous unitVector hd hL unitDet
    unitNormal _ g)

theorem reflect_parallelTransportTo (p : (collarCore).TotalSpace) (t : Times b) :
    reflectionMap (c.parallelTransportTo base hb p t) = c.parallelTransportTo base hb (reflectionMap p)
      (negateTime b t) := by
  apply (productCoordinates).injective
  rw [toProduct_reflect, toProduct_parallelTransportTo, toProduct_parallelTransportTo, toProduct_reflect]

theorem reflect_local (i : ChartIndex) (p : (collarCore).TotalSpace) (hp : p.proj.2 ∈ cover i) :
    (collarCore).localTriv i (reflectionMap p) =
      ((negateTime b p.proj.1, p.proj.2), (c.multiplier i (negateTime b p.proj.1, p.proj.2))⁻¹ *
        (localReflection c.slice unitVector hd hL unitDet unitNormal i p.proj.2 *
          (c.multiplier i p.proj * ((collarCore).localTriv i p).2))) := by
  have h := c.toProduct_local base hb i (reflectionMap p) hp
  rw [toProduct_reflect] at h
  have h' := bundleRho_local c.slice c.isOpen base hb c.sliceContinuous unitVector hd hL unitDet unitNormal i
    (productCoordinates p).2 hp
  change (sliceCore).localTriv i (bundleReflection (productCoordinates p).2) =
    (p.proj.2, localReflection c.slice unitVector hd hL unitDet unitNormal i p.proj.2 *
    ((sliceCore).localTriv i (productCoordinates p).2).2) at h'
  rw [toProduct_local] at h'
  · refine Prod.ext rfl ?_
    change ((collarCore).localTriv i (reflectionMap p)).2 =
      (c.multiplier i (reflectionMap p).proj)⁻¹ * (localReflection c.slice unitVector hd hL unitDet unitNormal
        i p.proj.2 *
        (c.multiplier i p.proj * ((collarCore).localTriv i p).2))
    rw [eq_inv_mul_iff_mul_eq]
    exact congrArg Prod.snd (h.symm.trans h')
  · exact hp

theorem reflect_square (p : (collarCore).TotalSpace) : reflectionMap (reflectionMap p) = p := by
  apply (productCoordinates).injective
  rw [toProduct_reflect, toProduct_reflect]
  exact Prod.ext (negateTime_square _) (bundleRho_square c.slice c.isOpen base hb
    c.sliceContinuous unitVector hd hL unitDet unitNormal _)

theorem reflect_both_eq_id (p : (collarCore).TotalSpace) :
    c.reflect base hb unitVector hd hL unitDet.opposite unitNormal.opposite (reflectionMap p) = p := by
  apply (productCoordinates).injective
  rw [toProduct_reflect, toProduct_reflect]
  exact Prod.ext (negateTime_square _) (bundleRho_both_eq_id c.slice c.isOpen base hb
    c.sliceContinuous unitVector hd hL unitDet unitNormal _)

theorem reflect_conjugate_eq_deck (p : (collarCore).TotalSpace) :
    c.reflect base hb unitVector hd hL unitDet.opposite unitNormal (reflectionMap p) = c.act base hb p
      (deck V) := by
  apply (productCoordinates).injective
  rw [toProduct_reflect, toProduct_reflect, toProduct_act]
  exact Prod.ext (negateTime_square _) (bundleRho_conjugate_eq_deck c.slice c.isOpen base hb
    c.sliceContinuous unitVector hd hL unitDet unitNormal _)

end Wormholes.PinPlus.PinC.Tube
