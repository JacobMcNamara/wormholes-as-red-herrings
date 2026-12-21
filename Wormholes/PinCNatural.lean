module

public import Wormholes.PinCAction

/-!
# Uniqueness and naturality of the Pinᶜ Hermitian structure

Equivariance extends the Clifford formula uniquely from the oriented
reduction. A map preserving the orientation and the normal in frame
coordinates intertwines the lifts of ρ. The two base spaces, atlases
and real orientation lines may differ.
-/

public section

namespace Wormholes.PinPlus.PinC

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V]

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  {ChartIndex : Type*} {cover : ChartIndex → Set M}
  (cocycle : Cocycle cover (pinC V)) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x,
    x ∈ cover (base x))
  (hc : ∀ i j, ContinuousOn (cocycle.transition i j) (cover i ∩ cover j))
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (cocycle.map (frame V)) DetLine) (unitNormal : UnitNormal smoothModel
    (cocycle.map (frame V)))

local notation "bundleCore" => cocycle.core ho base hb hc
local notation "bundleAction" => cocycle.act ho base hb hc
local notation "Y" => oriented cocycle ho base hb hc unitVector
local notation "normalSection" => frameNormal cocycle ho base hb hc unitNormal
local notation "bundleReflection" => bundleRho cocycle ho base hb hc unitVector hd hL unitDet unitNormal

include hd hL unitNormal in
/-- Every point is obtained from the oriented reduction by the right action. -/
theorem oriented_saturates (p : (bundleCore).TotalSpace) :
    ∃ q ∈ Y unitDet, ∃ g : pinC V, bundleAction q g = p := by
  rcases oriented_cases cocycle ho base hb hc unitVector hd hL unitDet p with hp | hp
  · exact ⟨p, hp, 1, cocycle.act_one ho base hb hc p⟩
  · have hq : bundleReflection p ∈ Y unitDet := by
      rw [← bundleRho_exchange cocycle ho base hb hc unitVector hd hL unitDet unitNormal, bundleRho_square]
      exact hp
    exact ⟨bundleReflection p, hq, _, (bundleRho_on_oriented cocycle ho base hb hc unitVector hd hL unitDet
      unitNormal _ hq).symm.trans
      (bundleRho_square cocycle ho base hb hc unitVector hd hL unitDet unitNormal p)⟩

/-- No formula on the opposite reduction is needed to specify the
equivariant lift. -/
theorem bundleRho_unique (f : (bundleCore).TotalSpace → (bundleCore).TotalSpace)
    (he : ∀ p k, f (bundleAction p k) = bundleAction (f p) k)
    (hf : ∀ p ∈ Y unitDet, f p = bundleAction p (incl V (reflectionLift (normalSection p)
      (frameNormal_unit cocycle ho base hb hc unitNormal p)))) :
    f = ⇑(bundleReflection) := by
  funext p
  obtain ⟨q, hq, k, rfl⟩ := oriented_saturates cocycle ho base hb hc unitVector hd hL unitDet unitNormal p
  rw [he, bundleRho_act, hf q hq, bundleRho_on_oriented cocycle ho base hb hc unitVector hd hL unitDet
    unitNormal q hq]

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {smoothModel' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M']
  {L' : Type*} [NormedAddCommGroup L'] [InnerProductSpace ℝ L']
  {J' : Type*} {U' : J' → Set M'}
  (cocycle' : Cocycle U' (pinC V)) (ho' : ∀ i, IsOpen (U' i)) (base' : M' → J')
  (hb' : ∀ x, x ∈ U' (base' x))
  (hc' : ∀ i j, ContinuousOn (cocycle'.transition i j) (U' i ∩ U' j))
  (d' : L') (hd' : ‖d'‖ = 1) (hL' : Module.finrank ℝ L' = 1)
  (unitDet' : UnitDetSection smoothModel' (cocycle'.map (frame V)) L') (unitNormal' : UnitNormal smoothModel'
    (cocycle'.map (frame V)))

local notation "P'" => cocycle'.core ho' base' hb' hc'
local notation "D'" => cocycle'.act ho' base' hb' hc'
local notation "Y'" => oriented cocycle' ho' base' hb' hc' d'
local notation "N'" => frameNormal cocycle' ho' base' hb' hc' unitNormal'
local notation "K'" => bundleRho cocycle' ho' base' hb' hc' d' hd' hL' unitDet' unitNormal'

omit [FiniteDimensional ℝ V] in
private theorem incl_reflection_congr {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : v = w) :
    incl V (reflectionLift v hv) = incl V (reflectionLift w hw) := by
  subst w
  rfl

theorem bundleRho_natural (f : (bundleCore).TotalSpace → (P').TotalSpace)
    (he : ∀ p k, f (bundleAction p k) = D' (f p) k)
    (ho₂ : ∀ p, f p ∈ Y' unitDet' ↔ p ∈ Y unitDet) (hn : ∀ p, N' (f p) = normalSection p)
    (p : (bundleCore).TotalSpace) : f (bundleReflection p) = K' (f p) := by
  have hl := incl_reflection_congr (frameNormal_unit cocycle' ho' base' hb' hc' unitNormal' (f p))
    (frameNormal_unit cocycle ho base hb hc unitNormal p) (hn p)
  rcases oriented_cases cocycle ho base hb hc unitVector hd hL unitDet p with hp | hp
  · rw [bundleRho_on_oriented cocycle ho base hb hc unitVector hd hL unitDet unitNormal p hp,
      bundleRho_on_oriented cocycle' ho' base' hb' hc' d' hd' hL' unitDet' unitNormal' (f p) ((ho₂ p).mpr hp),
        he, hl]
  · have hp' : f p ∈ Y' unitDet'.opposite := by
      rw [← oriented_compl cocycle' ho' base' hb' hc' d' hd' hL' unitDet', Set.mem_compl_iff, ho₂]
      exact Set.disjoint_left.mp (oriented_disjoint cocycle ho base hb hc unitVector unitDet).symm hp
    rw [bundleRho_on_opposite cocycle ho base hb hc unitVector hd hL unitDet unitNormal p hp,
      bundleRho_on_opposite cocycle' ho' base' hb' hc' d' hd' hL' unitDet' unitNormal' (f p) hp', he, hl]

end Wormholes.PinPlus.PinC
