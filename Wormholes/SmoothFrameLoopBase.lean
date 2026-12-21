module

public import Wormholes.SmoothFrameTransport
public import Wormholes.SmoothLoopTransportBase

/-!
# Marked arc lifts in the stabilized frame cover

An embedded arc has a continuous lift determined by its value at the left endpoint.
The right endpoint is given by the inverse frame-transport element, in
accordance with the left deck-action convention.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.ChartArc

open Set Topology
open PinPoint.Stable

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
  [MulAction FrameLifts E] {π : E → M} (hp : IsQuotientCoveringMap π FrameLifts)

/-- A lift of the parameter interval with a prescribed left frame. -/
def frameParameterLift (a : ChartArc M) (s : π ⁻¹' {a.left}) :
    C(Icc a.lo a.hi, E) := by
  let : ContractibleSpace (Icc a.lo a.hi) :=
    (convex_Icc a.lo a.hi).contractibleSpace ⟨a.lo, le_rfl, a.lt.le⟩
  let : LocallyPathConnectedSpace (Icc a.lo a.hi) :=
    (convex_Icc a.lo a.hi).locallyPathConnectedSpace
  exact (hp.isCoveringMap.existsUnique_continuousMap_lifts a.path
    ⟨a.lo, le_rfl, a.lt.le⟩ s.val s.property).choose

theorem frameParameterLift_spec (a : ChartArc M) (s : π ⁻¹' {a.left}) :
    a.frameParameterLift hp s ⟨a.lo, le_rfl, a.lt.le⟩ = s.val ∧
      π ∘ a.frameParameterLift hp s = a.path := by
  let : ContractibleSpace (Icc a.lo a.hi) :=
    (convex_Icc a.lo a.hi).contractibleSpace ⟨a.lo, le_rfl, a.lt.le⟩
  let : LocallyPathConnectedSpace (Icc a.lo a.hi) :=
    (convex_Icc a.lo a.hi).locallyPathConnectedSpace
  exact (hp.isCoveringMap.existsUnique_continuousMap_lifts a.path
    ⟨a.lo, le_rfl, a.lt.le⟩ s.val s.property).choose_spec.1

/-- The lifted arc as a continuous section over its image. -/
def frameLift (a : ChartArc M) (s : π ⁻¹' {a.left}) : C(Set.range a.path, E) :=
  (a.frameParameterLift hp s).comp
    ⟨a.embedding.toHomeomorph.symm, a.embedding.toHomeomorph.symm.continuous⟩

theorem frameLift_over (a : ChartArc M) (s : π ⁻¹' {a.left})
    (x : Set.range a.path) : π (a.frameLift hp s x) = x.val := by
  change π (a.frameParameterLift hp s (a.embedding.toHomeomorph.symm x)) = x.val
  exact (congrFun (a.frameParameterLift_spec hp s).2 _).trans
    (congrArg Subtype.val (a.embedding.toHomeomorph.apply_symm_apply x))

@[simp] theorem frameLift_path (a : ChartArc M) (s : π ⁻¹' {a.left})
    (x : Icc a.lo a.hi) :
    a.frameLift hp s ⟨a.path x, Set.mem_range_self x⟩ = a.frameParameterLift hp s x := by
  change a.frameParameterLift hp s (a.embedding.toHomeomorph.symm _) = _
  rw [a.embedding.toHomeomorph_symm_apply]

@[simp] theorem frameLift_left (a : ChartArc M) (s : π ⁻¹' {a.left}) :
    a.frameLift hp s ⟨a.left, ⟨_, rfl⟩⟩ = s.val :=
  (a.frameLift_path hp s _).trans (a.frameParameterLift_spec hp s).1

theorem frameLift_right (a : ChartArc M) (s : π ⁻¹' {a.left})
    (t : π ⁻¹' {a.right}) :
    a.frameLift hp s ⟨a.right, ⟨_, rfl⟩⟩ =
      (frameTransport hp a.traverse s t)⁻¹ • t.val := by
  let Γ : C(unitInterval, E) := (a.frameParameterLift hp s).comp
    ⟨Icc.convexComb ⟨a.lo, le_rfl, a.lt.le⟩ ⟨a.hi, a.lt.le, le_rfl⟩,
      Icc.continuous_convexComb _ _⟩
  have hΓ : π ∘ Γ = a.traverse := by
    funext z
    exact congrFun (a.frameParameterLift_spec hp s).2 _
  have h₀ : Γ 0 = s.val := by
    simpa [Γ] using (a.frameParameterLift_spec hp s).1
  have he := hp.isCoveringMap.monodromy_eq_apply_one hΓ h₀
  calc
    a.frameLift hp s ⟨a.right, ⟨_, rfl⟩⟩ = Γ 1 := by simp [Γ, right]
    _ = (hp.isCoveringMap.monodromy (.mk a.traverse) s : E) := he.symm
    _ = (frameTransport hp a.traverse s t)⁻¹ • t.val :=
      congrArg Subtype.val (frameTransport_endpoint hp a.traverse s t)

end Wormholes.SmoothOne.ChartArc
