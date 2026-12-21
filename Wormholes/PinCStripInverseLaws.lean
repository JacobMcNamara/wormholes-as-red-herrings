module

public import Wormholes.PinCStripInverse
public import Wormholes.PinCStripNatural

/-!
# Inverse laws for coupled strip isomorphisms

The atlas inverse cancels the original map on the entire bundle.
Its action on the two slice labels is the inverse action of the frame.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

open Set Filter
open scoped Topology

variable {V M VectorSpace ChartIndex M' E' J' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M] [TopologicalSpace M']
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {b : ℝ} {cover : ChartIndex → Set M} {U' : J' → Set M'}
  {coframes : TimeDependentCoframes V VectorSpace cover b} {coframes' : TimeDependentCoframes V E' U' b}
    {f : M → M'}
  (d : StripMap coframes coframes' le_rfl f)

variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (base' : M' → J') (hb' : ∀ y, y ∈ U' (base' y))

local notation "collarCore" => coframes.core base hb
local notation "T'" => coframes'.core base' hb'
local notation "onTimeStrip" => d.onStrip base hb base' hb'

theorem inverse_onStrip_left (hf : IsHomeomorph f) (p : (collarCore).TotalSpace) :
    (d.inverse hf).onStrip base' hb' base hb (onTimeStrip p) = p := by
  rcases p with ⟨⟨t,x⟩,u⟩
  change pinC V at u
  let r := hf.homeomorph.symm
  have hr : r (f x) = x := hf.homeomorph.symm_apply_apply _
  change (⟨(t,r (f x)), (d.atlas.change (base (r (f x))) (base' (f x)) (t,r (f x)))⁻¹ *
    (d.atlas.change (base x) (base' (f x)) (t,x) * u)⟩ : (collarCore).TotalSpace) = ⟨(t,x),u⟩
  rw [hr, inv_mul_cancel_left]

theorem inverse_onStrip_right (hf : IsHomeomorph f) (p : (T').TotalSpace) :
    onTimeStrip ((d.inverse hf).onStrip base' hb' base hb p) = p := by
  rcases p with ⟨⟨t,y⟩,u⟩
  change pinC V at u
  let r := hf.homeomorph.symm
  have hr : f (r y) = y := hf.homeomorph.apply_symm_apply _
  change (⟨(t,f (r y)), d.atlas.change (base (r y)) (base' (f (r y))) (t,r y) *
    ((d.atlas.change (base (r y)) (base' y) (t,r y))⁻¹ * u)⟩ : (T').TotalSpace) = ⟨(t,y),u⟩
  rw [hr, mul_inv_cancel_left]

variable {A H A' H' : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup A'] [NormedSpace ℝ A']
  [TopologicalSpace H] [TopologicalSpace H'] {smoothModel : ModelWithCorners ℝ A H}
  {smoothModel' : ModelWithCorners ℝ A' H'} [ChartedSpace H M] [ChartedSpace H' M']
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitDet : UnitDetSection smoothModel (coframes.fixed.slice.map (frame V)) DetLine)
  (unitDet' : UnitDetSection smoothModel' (coframes'.fixed.slice.map (frame V)) DetLine)
  (unitNormal : UnitNormal smoothModel (coframes.fixed.slice.map (frame V)))
  (unitNormal' : UnitNormal smoothModel' (coframes'.fixed.slice.map (frame V)))

theorem inverse_preservesOrientation (hf : IsHomeomorph f) (ho : d.PreservesOrientation unitDet unitDet') :
    (d.inverse hf).PreservesOrientation unitDet' unitDet := by
  intro j i y hy hx
  let r := hf.homeomorph.symm
  have hr : f (r y) = y := hf.homeomorph.apply_symm_apply _
  have hm := ho i j (r y) hx (by rwa [hr])
  rw [hr] at hm
  let k := frame V (d.atZero.change i j (r y))
  change LinearMap.det (frame V ((d.atZero.change i j (r y))⁻¹)).toLinearMap • unitDet'.coord j y =
    unitDet.coord i (r y)
  rw [map_inv, ← hm, ← mul_smul, ← LinearMap.det_comp]
  change LinearMap.det (k⁻¹ * k).toLinearMap • unitDet.coord i (r y) = _
  rw [inv_mul_cancel]
  change LinearMap.det (LinearMap.id : V →ₗ[ℝ] V) • _ = _
  rw [LinearMap.det_id, one_smul]

theorem inverse_preservesNormal (hf : IsHomeomorph f) (hn : d.PreservesNormal unitNormal unitNormal') :
    (d.inverse hf).PreservesNormal unitNormal' unitNormal := by
  intro j i y hy hx
  let r := hf.homeomorph.symm
  have hr : f (r y) = y := hf.homeomorph.apply_symm_apply _
  have hm := hn i j (r y) hx (by rwa [hr])
  rw [hr] at hm
  change frame V ((d.atZero.change i j (r y))⁻¹) (unitNormal'.coord j y) = unitNormal.coord i (r y)
  rw [map_inv, ← hm]
  exact (frame V (d.atZero.change i j (r y))).symm_apply_apply _

end Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap
