module

public import Wormholes.PinPlusBundleRho
public import Wormholes.PinPlusSpinBundleRho
public import Wormholes.PinPlusOrientationSign

/-!
# The two orientation reductions of the same Pin bundle

Membership is tested by the determinant in any one chart containing
the point. The normal reflection interchanges the two reductions.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open scoped Manifold ContDiff

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M] {s : Set M}

open CliffordAlgebra

variable {V DetLine : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]

local notation "C[" X "]" => CliffordAlgebra (form X)

variable [FiniteDimensional ℝ V]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}

local notation "π₊" => pinProjection V


namespace PinAtlas

variable (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex)
  (hb : ∀ x, x ∈ cover (base x))

local notation "pinCore" => pinAtlas.pinCore ho base hb

variable (unitVector : DetLine) (unitDet : UnitDetSection smoothModel cocycle DetLine)

local notation "A" => pinAtlas.localDet ho base hb unitVector

def oriented : Set (pinCore).TotalSpace := {p | ∀ i, p.proj ∈ cover i → A i p = unitDet.coord i p.proj}

local notation "orientedFrame" => pinAtlas.oriented ho base hb unitVector

theorem localDet_change (i j : ChartIndex) (p : (pinCore).TotalSpace) (hi : p.proj ∈ cover i)
    (hj : p.proj ∈ cover j) :
    LinearMap.det (cocycle.transition i j p.proj).toLinearMap • A i p = A j p := by
  have he : ((pinCore).localTriv j p).2 =
      pinAtlas.lifts.transition i j p.proj * ((pinCore).localTriv i p).2 := by
    change pinAtlas.lifts.transition (base p.proj) j p.proj * (show pinPlus V from p.snd) =
      _ * (pinAtlas.lifts.transition (base p.proj) i p.proj * (show pinPlus V from p.snd))
    rw [← mul_assoc, pinAtlas.lifts.transition_comp _ i j _ (hb _) hi hj]
  rw [localDet, localDet, he, map_mul, projection_transition, ← mul_smul,
    ← LinearMap.det_comp]
  rfl

theorem mem_oriented_iff (i : ChartIndex) (p : (pinCore).TotalSpace) (hi : p.proj ∈ cover i) :
    p ∈ orientedFrame unitDet ↔ A i p = unitDet.coord i p.proj := by
  refine ⟨fun h => h i hi, fun h j hj => ?_⟩
  rw [← pinAtlas.localDet_change ho base hb unitVector i j p hi hj, h, unitDet.change i j _ ⟨hi,hj⟩]

theorem localDet_unit (hd : ‖unitVector‖ = 1) (i : ChartIndex) (p : (pinCore).TotalSpace) : ‖A i p‖ = 1 := by
  rw [localDet]
  rcases orthogonal_det_cases (π₊ ((pinCore).localTriv i p).2) with h|h
  · rw [h, one_smul, hd]
  · rw [h, neg_one_smul, norm_neg, hd]

theorem oriented_disjoint : Disjoint (orientedFrame unitDet) (orientedFrame unitDet.opposite) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  let i := base p.proj
  have h : unitDet.coord i p.proj = -unitDet.coord i p.proj :=
    (hp i (hb _)).symm.trans (hq i (hb _))
  have h₂ : (2 : ℝ) • unitDet.coord i p.proj = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  have hz := (smul_eq_zero.mp h₂).resolve_left (by norm_num)
  have hu := unitDet.unit i p.proj (hb _)
  rw [hz, norm_zero] at hu
  exact zero_ne_one hu

theorem oriented_cases (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1) (p : (pinCore).TotalSpace) :
    p ∈ orientedFrame unitDet ∨ p ∈ orientedFrame unitDet.opposite := by
  let i := base p.proj
  have hi : p.proj ∈ cover i := hb _
  have hu := unitDet.unit i p.proj hi
  have hz : unitDet.coord i p.proj ≠ 0 := by
    intro he
    rw [he, norm_zero] at hu
    exact zero_ne_one hu
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero' _ hz).mp hL (A i p)
  have hr' := pinAtlas.localDet_unit ho base hb unitVector hd i p
  rw [← hr, norm_smul, hu, mul_one, Real.norm_eq_abs] at hr'
  rw [mem_oriented_iff pinAtlas ho base hb unitVector unitDet i p hi,
    mem_oriented_iff pinAtlas ho base hb unitVector unitDet.opposite i p hi, ← hr]
  rcases (abs_eq zero_le_one).mp hr' with h|h
  · left; rw [h, one_smul]
  · right; rw [h, neg_one_smul]; rfl

theorem oriented_compl (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1) :
    (orientedFrame unitDet)ᶜ = orientedFrame unitDet.opposite := by
  ext p
  exact ⟨fun hp => (pinAtlas.oriented_cases ho base hb unitVector unitDet hd hL p).resolve_left hp,
    fun hq hp => Set.disjoint_left.mp (pinAtlas.oriented_disjoint ho base hb unitVector unitDet) hp hq⟩

variable (unitNormal : UnitNormal smoothModel cocycle)
local notation "normalMap" => pinAtlas.normalMap ho base hb unitNormal

theorem normalMap_oriented (p : (pinCore).TotalSpace) :
    normalMap p ∈ orientedFrame unitDet.opposite ↔ p ∈ orientedFrame unitDet := by
  let i := base p.proj
  rw [mem_oriented_iff pinAtlas ho base hb unitVector unitDet.opposite i (normalMap p) (hb p.proj),
    mem_oriented_iff pinAtlas ho base hb unitVector unitDet i p (hb p.proj), normalMap_det pinAtlas ho base
      hb unitNormal unitVector i p (hb _)]
  exact neg_inj

end PinAtlas

end Wormholes.PinPlus
