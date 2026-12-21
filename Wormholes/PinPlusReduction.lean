module

public import Wormholes.PinPlusOriented

/-!
# Topology and action on the two reductions

Inside a single Pin bundle the two orientation classes form a clopen
partition. The determinant-one frame changes act freely and transitively
in each fiber of either class.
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
local notation "atlasAction" => pinAtlas.lifts.act ho base hb pinAtlas.continuous

variable (unitVector : DetLine) (unitDet : UnitDetSection smoothModel cocycle DetLine)
local notation "orientedFrame" => pinAtlas.oriented ho base hb unitVector
local notation "A" => pinAtlas.localDet ho base hb unitVector

theorem oriented_closed : IsClosed (orientedFrame unitDet) := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun p hp => ?_)
  let i := base p.proj
  have h := (FiberBundle.continuousAt_totalSpace (pinPlus V)
    (id : (pinCore).TotalSpace → (pinCore).TotalSpace) (x₀ := p)).mp continuousAt_id
  have h₁ : ContinuousAt (fun q : (pinCore).TotalSpace => q.proj) p := h.1
  have h₂ : ContinuousAt (fun q : (pinCore).TotalSpace => ((pinCore).localTriv i q).2) p := h.2
  have hu := (ho i).mem_nhds (show p.proj ∈ cover i from hb p.proj)
  have hv : ContinuousAt (fun q : (pinCore).TotalSpace => unitDet.coord i q.proj) p :=
    ((unitDet.smooth i).continuousOn.continuousAt hu).comp h₁
  have hw : ContinuousAt (A i) p :=
    (((continuous_orthogonal_det V).comp pinProjection_continuous).continuousAt.comp h₂).smul
      continuousAt_const
  have he : A i p ≠ unitDet.coord i p.proj :=
    fun hq => hp ((pinAtlas.mem_oriented_iff ho base hb unitVector unitDet i p (hb _)).mpr hq)
  filter_upwards [h₁.preimage_mem_nhds hu, (hw.ne_iff_eventually_ne hv).mp he] with q hq hne
  exact fun hq' => hne (hq' i hq)

theorem oriented_clopen (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1) :
    IsClopen (orientedFrame unitDet) := by
  refine ⟨pinAtlas.oriented_closed ho base hb unitVector unitDet, isClosed_compl_iff.mp ?_⟩
  rw [oriented_compl pinAtlas ho base hb unitVector unitDet hd hL]
  exact pinAtlas.oriented_closed ho base hb unitVector unitDet.opposite

theorem localDet_act (i : ChartIndex) (p : (pinCore).TotalSpace) (k : pinPlus V) :
    A i (atlasAction p k) = LinearMap.det (π₊ k).toLinearMap • A i p := by
  rw [localDet, localDet, Cocycle.localTriv_act, ← mul_smul, mul_comm]
  change LinearMap.det (π₊ (((pinCore).localTriv i p).2 * k)).toLinearMap • unitVector = _
  rw [map_mul, ← LinearMap.det_comp]
  rfl

theorem oriented_act_iff (p : (pinCore).TotalSpace) (hp : p ∈ orientedFrame unitDet) (k : pinPlus V) :
    atlasAction p k ∈ orientedFrame unitDet ↔ LinearMap.det (π₊ k).toLinearMap = 1 := by
  rcases orthogonal_det_cases (π₊ k) with h|h
  · refine iff_of_true (fun i hi => ?_) h
    rw [localDet_act, h, one_smul]
    exact hp i hi
  · have he : atlasAction p k ∈ orientedFrame unitDet.opposite := by
      intro i hi
      rw [localDet_act, h, neg_one_smul, hp i hi]
      rfl
    exact iff_of_false (fun hq => Set.disjoint_left.mp
      (pinAtlas.oriented_disjoint ho base hb unitVector unitDet) hq he) (by rw [h]; norm_num)

theorem oriented_transitive (p q : (pinCore).TotalSpace) (hp : p ∈ orientedFrame unitDet)
    (hq : q ∈ orientedFrame unitDet)
    (he : p.proj = q.proj) :
    ∃! k : pinPlus V, LinearMap.det (π₊ k).toLinearMap = 1 ∧ atlasAction p k = q := by
  obtain ⟨k, hk, hu⟩ := pinAtlas.lifts.existsUnique_act ho base hb pinAtlas.continuous p q he
  refine ⟨k, ⟨(pinAtlas.oriented_act_iff ho base hb unitVector unitDet p hp k).mp ?_, hk⟩, fun y hy => hu y hy.2⟩
  rwa [hk]

theorem oriented_surjective (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1) (unitNormal :
    UnitNormal smoothModel cocycle)
    (x : M) : ∃ p ∈ orientedFrame unitDet, (pinCore).proj p = x := by
  let p : (pinCore).TotalSpace := ⟨x, (1 : pinPlus V)⟩
  rcases pinAtlas.oriented_cases ho base hb unitVector unitDet hd hL p with h|h
  · exact ⟨p, h, rfl⟩
  · have hq := (pinAtlas.normalMap_oriented ho base hb unitVector unitDet.opposite unitNormal p).mpr h
    rw [UnitDetSection.opposite_twice] at hq
    exact ⟨_, hq, rfl⟩

def restrictedNormal (unitNormal : UnitNormal smoothModel cocycle) :
    (orientedFrame unitDet) ≃ₜ (orientedFrame unitDet.opposite) :=
  (pinAtlas.normalEquiv ho base hb unitNormal).subtype (p := fun p => p ∈ orientedFrame unitDet)
    (q := fun p => p ∈ orientedFrame unitDet.opposite) fun p =>
      (pinAtlas.normalMap_oriented ho base hb unitVector unitDet unitNormal p).symm

end PinAtlas

end Wormholes.PinPlus
