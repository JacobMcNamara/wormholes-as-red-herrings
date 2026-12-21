module

public import Wormholes.PinCProjection
public import Wormholes.PinPlusSignedNormal
public import Wormholes.PinPlusOrientationSign

/-!
# Orientation and normal coordinates on a Pinᶜ bundle

The labels use the frame projection. Their expressions in an arbitrary
chart agree with those in the chosen chart at each point. Both labels
are invariant under the common central deck transformation.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M]
  {V DetLine : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  {ChartIndex : Type*} {cover : ChartIndex → Set M}
  (cocycle : Cocycle cover (pinC V)) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x,
    x ∈ cover (base x))
  (hc : ∀ i j, ContinuousOn (cocycle.transition i j) (cover i ∩ cover j))
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (cocycle.map (frame V)) DetLine) (unitNormal : UnitNormal smoothModel
    (cocycle.map (frame V)))

local notation "bundleCore" => cocycle.core ho base hb hc
local notation "bundleAction" => cocycle.act ho base hb hc
local notation "π" => frame V

def oriented : Set (bundleCore).TotalSpace :=
  {p | LinearMap.det (π (show pinC V from p.snd)).toLinearMap • unitVector = unitDet.coord (base p.proj) p.proj}

local notation "Y" => oriented cocycle ho base hb hc unitVector

theorem mem_oriented_iff (i : ChartIndex) (p : (bundleCore).TotalSpace) (hi : p.proj ∈ cover i) :
    p ∈ Y unitDet ↔ LinearMap.det (π ((bundleCore).localTriv i p).2).toLinearMap • unitVector =
      unitDet.coord i p.proj := by
  let k := (show pinC V from p.snd)
  let t := cocycle.transition (base p.proj) i p.proj
  change LinearMap.det (π k).toLinearMap • unitVector = unitDet.coord (base p.proj) p.proj ↔
    LinearMap.det (π (t * k)).toLinearMap • unitVector = unitDet.coord i p.proj
  rw [map_mul, ← unitDet.change (base p.proj) i p.proj ⟨hb _, hi⟩, Cocycle.transition_map]
  change _ ↔ LinearMap.det ((π t).toLinearMap.comp (π k).toLinearMap) • unitVector =
    LinearMap.det (π t).toLinearMap • unitDet.coord (base p.proj) p.proj
  rw [LinearMap.det_comp, mul_smul]
  rcases orthogonal_det_cases (π t) with h | h
  · rw [h, one_smul, one_smul]
  · rw [h, neg_one_smul, neg_one_smul, neg_inj]

theorem oriented_disjoint : Disjoint (Y unitDet) (Y unitDet.opposite) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  let i := base p.proj
  have he : unitDet.coord i p.proj = -unitDet.coord i p.proj :=
    Eq.trans (Eq.symm hp) hq
  have h₂ : (2 : ℝ) • unitDet.coord i p.proj = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp he
  have hz := (smul_eq_zero.mp h₂).resolve_left (by norm_num)
  have hu := unitDet.unit i p.proj (hb _)
  rw [hz, norm_zero] at hu
  exact zero_ne_one hu

include hd hL in
theorem oriented_cases (p : (bundleCore).TotalSpace) : p ∈ Y unitDet ∨ p ∈ Y unitDet.opposite := by
  let i := base p.proj
  let f := π (show pinC V from p.snd)
  have hu := unitDet.unit i p.proj (hb _)
  have hz : unitDet.coord i p.proj ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero' _ hz).mp hL
    (LinearMap.det f.toLinearMap • unitVector)
  have he : ‖LinearMap.det f.toLinearMap • unitVector‖ = 1 := by
    rcases orthogonal_det_cases f with h | h
    · rw [h, one_smul, hd]
    · rw [h, neg_one_smul, norm_neg, hd]
  rw [← hr, norm_smul, hu, mul_one, Real.norm_eq_abs] at he
  change LinearMap.det f.toLinearMap • unitVector = unitDet.coord i p.proj ∨
    LinearMap.det f.toLinearMap • unitVector = -unitDet.coord i p.proj
  rw [← hr]
  rcases (abs_eq zero_le_one).mp he with h | h
  · exact .inl (by rw [h, one_smul])
  · exact .inr (by rw [h, neg_one_smul])

include hd hL in
theorem oriented_compl : (Y unitDet)ᶜ = Y unitDet.opposite := by
  ext p
  exact ⟨fun hp => (oriented_cases cocycle ho base hb hc unitVector hd hL unitDet p).resolve_left hp,
    fun hq hp => Set.disjoint_left.mp (oriented_disjoint cocycle ho base hb hc unitVector unitDet) hp hq⟩

theorem deck_oriented_iff (p : (bundleCore).TotalSpace) : bundleAction p (deck V) ∈ Y unitDet ↔
    p ∈ Y unitDet := by
  change LinearMap.det (π ((show pinC V from p.snd) * deck V)).toLinearMap • unitVector =
    unitDet.coord (base p.proj) p.proj ↔ _
  rw [map_mul, frame_deck, mul_one]
  rfl

def frameNormal (p : (bundleCore).TotalSpace) : V :=
  (π (show pinC V from p.snd)).symm (unitNormal.coord (base p.proj) p.proj)

local notation "normalSection" => frameNormal cocycle ho base hb hc unitNormal

theorem frameNormal_unit (p : (bundleCore).TotalSpace) : ‖normalSection p‖ = 1 :=
  (LinearIsometryEquiv.norm_map _ _).trans (unitNormal.unit _ _ (hb _))

theorem frameNormal_local (i : ChartIndex) (p : (bundleCore).TotalSpace) (hi : p.proj ∈ cover i) :
    normalSection p = (π ((bundleCore).localTriv i p).2).symm (unitNormal.coord i p.proj) := by
  change _ = (π (cocycle.transition (base p.proj) i p.proj * (show pinC V from p.snd))).symm _
  rw [map_mul, ← cocycle.transition_map]
  apply (LinearIsometryEquiv.eq_symm_apply _).mpr
  change (cocycle.map (π)).transition (base p.proj) i p.proj
    (π (show pinC V from p.snd) (normalSection p)) = unitNormal.coord i p.proj
  rw [frameNormal, LinearIsometryEquiv.apply_symm_apply]
  exact unitNormal.change _ _ _ ⟨hb p.proj, hi⟩

theorem frameNormal_opposite (p : (bundleCore).TotalSpace) :
    frameNormal cocycle ho base hb hc unitNormal.opposite p = -(normalSection p) :=
  map_neg (π (show pinC V from p.snd)).symm (unitNormal.coord (base p.proj) p.proj)

theorem frameNormal_act (p : (bundleCore).TotalSpace) (k : pinC V) :
    normalSection (bundleAction p k) = (π k).symm (normalSection p) := by
  change (π ((show pinC V from p.snd) * k)).symm (unitNormal.coord (base p.proj) p.proj) = _
  rw [map_mul]
  rfl

theorem frameNormal_deck (p : (bundleCore).TotalSpace) :
    normalSection (bundleAction p (deck V)) = normalSection p := by
  rw [frameNormal_act, frame_deck]
  rfl

end Wormholes.PinPlus.PinC
