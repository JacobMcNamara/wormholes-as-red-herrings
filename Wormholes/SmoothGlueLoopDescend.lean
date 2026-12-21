module

public import Mathlib

/-! # Descending a continuous map through a compact quotient -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology

/-- A continuous map constant on the fibers of a compact-to-Hausdorff map
descends continuously to its image. No separation property is required
of the target of the descended map. -/
theorem exists_descended_continuousMap {K E N : Type*}
    [TopologicalSpace K] [TopologicalSpace E] [TopologicalSpace N]
    [CompactSpace K] [T2Space N] (f : C(K, N)) (g : C(K, E))
    (hf : ∀ x y, f x = f y → g x = g y) :
    ∃ F : C(Set.range f, E), ∀ x, F ⟨f x, Set.mem_range_self x⟩ = g x := by
  let q : K → Set.range f := fun x => ⟨f x, Set.mem_range_self x⟩
  have hq : Function.Surjective q := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have hc : Continuous q := f.continuous.subtype_mk _
  have hquot : IsQuotientMap q := hc.isClosedMap.isQuotientMap hc hq
  let F : Set.range f → E := fun y => g (hq y).choose
  have hF : F ∘ q = g := by
    funext x
    exact hf _ x (congrArg Subtype.val (hq (q x)).choose_spec)
  refine ⟨⟨F, hquot.continuous_iff.mpr ?_⟩, fun x => congrFun hF x⟩
  rw [hF]
  exact g.continuous

end Wormholes.SmoothOne
