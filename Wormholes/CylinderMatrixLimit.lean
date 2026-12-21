module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Letting the auxiliary cylinder parameters tend to zero

Use the semigroup law and strong convergence at zero, as in (4.8),
to pass to the limit in a matrix coefficient. The action of D(r)
on the vectors in question is expressed in terms of a single
bounded operator T. No uniform norm estimate on D(r) is needed.
-/

public section

open Filter
open scoped Topology

namespace Wormholes

variable {H K W : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Pass to the limit r ↓ 0 in the matrix coefficient for gluing.
Only the strong limit at zero, the positive semigroup law, and continuity
of the collared vector at positive parameters are used. -/
theorem inner_cylinder_limit
    (C : ℝ → H →L[ℂ] H)
    (hsemigroup : ∀ r s, 0 < r → 0 < s → C (r + s) = (C r).comp (C s))
    (hstrong : ∀ x, Tendsto (fun r => C r x) (𝓝[>] (0 : ℝ)) (𝓝 x))
    (q : H →L[ℂ] K →L[ℂ] W) (w : ℝ → K)
    (hw : ContinuousOn w (Set.Ioi 0))
    (D : ℝ → W →L[ℂ] W) (T : W →L[ℂ] W)
    (hT : ∀ r s, 0 < r → 0 < s → ∀ x,
      D r (q x (w s)) = T (q (C r x) (w (s + (r + r)))))
    (hglue : ∀ r s t, 0 < r → 0 < s → 0 < t → ∀ x y,
      inner ℂ (q (C r x) (w s)) (D r (q (C r y) (w t))) =
        inner ℂ x (C ((s + t) + (r + r + r + r + r)) y))
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x y : H) :
    inner ℂ (q x (w s)) (T (q y (w t))) = inner ℂ x (C (s + t) y) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have htwo : Tendsto (fun r : ℝ => r + r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [zero_add] using hr.add hr, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact add_pos hr hr
  have hfive : Tendsto (fun r : ℝ => r + r + r + r + r)
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [zero_add] using (((hr.add hr).add hr).add hr).add hr, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact add_pos (add_pos (add_pos (add_pos hr hr) hr) hr) hr
  have hshift : Tendsto (fun r : ℝ => t + (r + r)) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
    simpa only [zero_add, add_zero] using (hr.add hr).const_add t
  have hwlim : Tendsto (fun r : ℝ => w (t + (r + r)))
      (𝓝[>] (0 : ℝ)) (𝓝 (w t)) :=
    (hw.continuousAt (Ioi_mem_nhds ht)).tendsto.comp hshift
  have hl : Tendsto (fun r : ℝ => q (C r x) (w s))
      (𝓝[>] (0 : ℝ)) (𝓝 (q x (w s))) :=
    q.continuous₂.continuousAt.tendsto.comp ((hstrong x).prodMk_nhds tendsto_const_nhds)
  have hq : Tendsto (fun r : ℝ => q (C (r + r) y) (w (t + (r + r))))
      (𝓝[>] (0 : ℝ)) (𝓝 (q y (w t))) :=
    q.continuous₂.continuousAt.tendsto.comp (((hstrong y).comp htwo).prodMk_nhds hwlim)
  have hlhs := hl.inner (𝕜 := ℂ) (T.continuous.continuousAt.tendsto.comp hq)
  have hright : Tendsto (fun r : ℝ => C (s + t) (C (r + r + r + r + r) y))
      (𝓝[>] (0 : ℝ)) (𝓝 (C (s + t) y)) :=
    (C (s + t)).continuous.continuousAt.tendsto.comp ((hstrong y).comp hfive)
  apply tendsto_nhds_unique hlhs
  apply ((tendsto_const_nhds : Tendsto (fun _ : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 x)).inner
    hright).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hh := hglue r s t hr hs ht x y
  have hcomp : C r (C r y) = C (r + r) y := by
    rw [hsemigroup r r hr hr, ContinuousLinearMap.comp_apply]
  rw [hT r t hr ht, hcomp] at hh
  rw [hsemigroup (s + t) (r + r + r + r + r) (add_pos hs ht)
    (add_pos (add_pos (add_pos (add_pos hr hr) hr) hr) hr),
    ContinuousLinearMap.comp_apply] at hh
  exact hh.symm

end Wormholes
