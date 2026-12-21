module

public import Wormholes.IntervalOnePointEndpoints

/-!
# The left cylinder contraction for a single point

Gluing three pairs of endpoints gives one interval through all eight
endpoints. No circle is created and the surviving input has weight +1.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.OnePointContraction

open SignModel IntervalDiagram TracePairingData
open scoped Classical

/-- An explicit enumeration of the three middle seams. -/
def cuts : List (SignedEndpointPair Space) := [middle PointIndex PointIndex firstPoint,
    middle PointIndex PointIndex secondPoint, middle PointIndex PointIndex thirdPoint]

theorem cuts_nodup : cuts.Nodup := by
  simp [cuts, middle, firstPoint, secondPoint, thirdPoint]

theorem point_cases (x : Triple) : x = firstPoint ∨ x = secondPoint ∨ x = thirdPoint := by
  rcases x with (x | x) | x <;> fin_cases x <;> simp [firstPoint, secondPoint, thirdPoint]

theorem mem_cuts (s : SignedEndpointPair Space) : s ∈ cuts ↔ s ∈ joins PointIndex Triple PointIndex := by
  simp only [joins, Finset.mem_image, mem_points, true_and]
  constructor
  · intro hs
    simp only [cuts, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨firstPoint, rfl⟩
    · exact ⟨secondPoint, rfl⟩
    · exact ⟨thirdPoint, rfl⟩
  · rintro ⟨x, rfl⟩
    rcases point_cases x with rfl | rfl | rfl <;> simp [cuts]

theorem glue_eq_cuts : gluingData.glue (joins PointIndex Triple PointIndex) = gluingData.run cuts := by
  have hr : gluingData.Ready (joins PointIndex Triple PointIndex) := joins_ready_gluingData left.dag
    (post rev left)
  exact (hr.run_eq_glue cuts_nodup mem_cuts).symm

/-- The outgoing continuation retains positive transport from the input. -/
theorem run_weight_input : (gluingData.run cuts).weight input = 1 := by
  simp [cuts, IntervalGluingData.run_cons, IntervalGluingData.run_nil, IntervalGluingData.sew,
    SignedEndpointPair.Away,
    middle, input, firstPoint, secondPoint, thirdPoint, initialMate, initialWeight]

/-- Every splice joins two distinct intervals, so no closed component is added. -/
theorem run_closed : (gluingData.run cuts).closed = 1 := by
  simp [cuts, IntervalGluingData.run_cons, IntervalGluingData.run_nil, IntervalGluingData.sew,
    IntervalGluingData.extra, SignedEndpointPair.Away,
    middle, firstPoint, secondPoint, thirdPoint, initialMate, initialWeight]

private theorem point_eq_ident (f : IntervalBordism PointIndex PointIndex)
    (hw : f.gluingData.weight (.inl 0) = 1) (hc : f.gluingData.closed = 1) : f = IntervalDiagram.ident PointIndex := by
  have hm : f.gluingData.mate (.inl 0) = .inr 0 := by
    rcases he : f.gluingData.mate (.inl 0) with x | x <;> fin_cases x
    · exact (f.full (.inl 0) he).elim
    · rfl
  have ho : f.gluingData.mate (.inr 0) = .inl 0 := f.valid.symm hm
  have hwo : f.gluingData.weight (.inr 0) = -1 := by
    simpa only [hm, hw] using f.valid.rev (.inl 0) (f.full (.inl 0))
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · funext x
    rcases x with x | x <;> fin_cases x
    · exact hm
    · exact ho
  · funext x
    rcases x with x | x <;> fin_cases x
    · exact hw
    · exact hwo
  · exact hc

/-- The local reversed-tripod contraction is exactly the one-point cylinder. -/
theorem contraction : IntervalDiagram.comp left.dag (IntervalDiagram.post rev left) =
    IntervalDiagram.ident PointIndex := by
  apply point_eq_ident
  · have he := congrArg
      (fun q : IntervalGluingData Space => q.weight (outer PointIndex Triple PointIndex (Sum.inl 0)))
      (comp_pad left.dag (post rev left))
    rw [IntervalGluingData.pad_weight] at he
    change (comp left.dag (post rev left)).gluingData.weight (.inl 0) =
      (gluingData.glue (joins PointIndex Triple PointIndex)).weight input at he
    rwa [glue_eq_cuts, run_weight_input] at he
  · have he := congrArg IntervalGluingData.closed (comp_pad left.dag (post rev left))
    change (comp left.dag (post rev left)).gluingData.closed =
      (gluingData.glue (joins PointIndex Triple PointIndex)).closed at he
    rwa [glue_eq_cuts, run_closed] at he

end Wormholes.PinPair.IntervalModel.OnePointContraction
