module

public import Mathlib

/-!
# Interval interiors in the nonnegative real half-line

An interior point of a closed interval in `NNReal` lies strictly between its
endpoints exactly when it is not the endpoint of the ambient half-line.
-/

public section

namespace Wormholes.SmoothOne

open Set

theorem nnreal_Icc_interior {l h y : NNReal} (hy : y ∈ interior (Icc l h)) :
    (y ∈ Ioo l h ↔ y ≠ 0) := by
  constructor
  · intro hy'
    exact ne_of_gt (lt_of_le_of_lt (zero_le : (0 : NNReal) ≤ l) hy'.1)
  · intro hy0
    have hyh : y < h := by
      have hy' := interior_mono Icc_subset_Iic_self hy
      simpa only [interior_Iic, mem_Iio] using hy'
    refine ⟨?_, hyh⟩
    by_cases hl : l = 0
    · simpa only [hl] using (pos_iff_ne_zero.mpr hy0)
    · have hlpos : (0 : NNReal) < l := pos_iff_ne_zero.mpr hl
      have hbelow : (Iio l).Nonempty := ⟨(0 : NNReal), hlpos⟩
      have hy' := interior_mono Icc_subset_Ici_self hy
      simpa only [interior_Ici' hbelow, mem_Ioi] using hy'

end Wormholes.SmoothOne
