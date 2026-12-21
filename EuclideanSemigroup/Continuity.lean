module

public import EuclideanSemigroup.ApproximateIdentity
public import EuclideanSemigroup.Bound

/-!
# Strong continuity from collar cutting

A vector in the range of a positive-time operator is a continuity point at
zero by the semigroup law and norm continuity at that fixed positive time.
This gives a criterion using the union of the ranges, or a densely spanning
family whose vectors can each be factored through some positive time.
-/

public section

open Filter Set
open scoped Topology

namespace EuclideanSemigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The union of the ranges of all positive-length cylinder operators. -/
def cylinderJointRange (T : ℝ → H →L[ℂ] H) : Set H :=
  {x | ∃ t : ℝ, 0 < t ∧ x ∈ Set.range (T t)}

/-- A state in the range of a positive-length cylinder converges under
cylinders tending to zero. This needs neither self-adjointness nor a bound
near zero; continuity at the fixed positive length is enough. -/
theorem cylinder_tendsto_on_range
    (T : ℝ → H →L[ℂ] H)
    (hadd : ∀ s t, 0 < s → 0 < t → T (s + t) = T s * T t)
    (hcontinuous : ContinuousOn T (Ioi (0 : ℝ)))
    {s : ℝ} (hs : 0 < s) (y : H) :
    Tendsto (fun t => T t (T s y)) (𝓝[>] 0) (𝓝 (T s y)) := by
  have hcont : ContinuousAt (fun r => T r y) s :=
    (hcontinuous.continuousAt (Ioi_mem_nhds hs)).clm_apply continuousAt_const
  have hshift : Tendsto (fun t : ℝ => t + s) (𝓝[>] 0) (𝓝 s) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_add] using
      hid.add (tendsto_const_nhds : Tendsto (fun _ : ℝ => s) (𝓝[>] 0) (𝓝 s))
  have hmain : Tendsto (fun t => T (t + s) y) (𝓝[>] 0) (𝓝 (T s y)) :=
    hcont.tendsto.comp hshift
  apply hmain.congr'
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos] with t ht
  rw [hadd t s ht hs]
  rfl

/-- Collar cutting on a densely spanning state family implies strong
continuity at zero for self-adjoint cylinder semigroups. The cut length may
depend on the state. -/
theorem cylinder_strong_tendsto_of_collars [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H)
    (hadd : ∀ s t, 0 < s → 0 < t → T (s + t) = T s * T t)
    (hsa : ∀ t, 0 < t → IsSelfAdjoint (T t))
    (hcontinuous : ContinuousOn T (Ioi (0 : ℝ)))
    {I : Type*} (v : I → H)
    (hspan : Dense (↑(Submodule.span ℂ (Set.range v)) : Set H))
    (hcut : ∀ i, ∃ s : ℝ, 0 < s ∧ v i ∈ Set.range (T s)) :
    ∀ x : H, Tendsto (fun t => T t x) (𝓝[>] 0) (𝓝 x) := by
  apply cylinder_strong_tendsto_of_dense_of_norm_continuous
    T hadd hsa hcontinuous hspan
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨s, hs, y, hy⟩ := hcut i
      rw [← hy]
      exact cylinder_tendsto_on_range T hadd hcontinuous hs y
  | zero =>
      simpa only [map_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : H)) (𝓝[>] 0) (𝓝 0))
  | add x y hx hy hcx hcy =>
      simpa only [map_add] using hcx.add hcy
  | smul c x hx hcx =>
      simpa only [map_smul] using hcx.const_smul c

/-- If a cylinder family converges strongly to the identity, its positive
joint range is dense. No semigroup or self-adjointness assumption is needed
for this direction. -/
theorem dense_cylinderJointRange_of_strong_tendsto
    (T : ℝ → H →L[ℂ] H)
    (hconv : ∀ x : H, Tendsto (fun t => T t x) (𝓝[>] 0) (𝓝 x)) :
    Dense (cylinderJointRange T) :=
  dense_positiveRanges (fun t => T t) hconv

/-- For norm-continuous self-adjoint positive-length semigroups, strong
convergence to the identity at zero is equivalent to density of the union
of the positive-length ranges. -/
theorem cylinder_strong_tendsto_iff_dense_jointRange [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H)
    (hadd : ∀ s t, 0 < s → 0 < t → T (s + t) = T s * T t)
    (hsa : ∀ t, 0 < t → IsSelfAdjoint (T t))
    (hcontinuous : ContinuousOn T (Ioi (0 : ℝ))) :
    (∀ x : H, Tendsto (fun t => T t x) (𝓝[>] 0) (𝓝 x)) ↔
      Dense (cylinderJointRange T) := by
  refine ⟨dense_cylinderJointRange_of_strong_tendsto T, ?_⟩
  intro hD
  apply cylinder_strong_tendsto_of_dense_of_norm_continuous T hadd hsa hcontinuous hD
  intro x hx
  obtain ⟨s, hs, y, rfl⟩ := hx
  exact cylinder_tendsto_on_range T hadd hcontinuous hs y

end EuclideanSemigroup
