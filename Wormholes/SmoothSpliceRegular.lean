module

public import Wormholes.SmoothSplice

/-!
# An interval splice preserves all remaining degrees
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

namespace Decomposition
variable {P : Decomposition M} {v : M} {B : Set M}

namespace Splice
variable (J : P.Splice v)

theorem merge_injective {x : M} (hne : x ≠ v) :
    InjOn J.merge (↑(P.adjacent x)) := by
  intro r hr s hs he
  obtain ⟨hrt,hxr⟩ := P.mem_adjacent.mp hr
  obtain ⟨hst,hxs⟩ := P.mem_adjacent.mp hs
  by_cases hvr : v ∈ closure r <;> by_cases hvs : v ∈ closure s
  · have hr' := P.mem_adjacent.mpr ⟨hrt,hvr⟩
    have hs' := P.mem_adjacent.mpr ⟨hst,hvs⟩
    rw [J.adj,Finset.mem_insert,Finset.mem_singleton] at hr' hs'
    have hp : x ∉ closure J.leftRegion ∩ closure J.rightRegion := by rw [J.meet]; exact hne
    rcases hr' with rfl|rfl <;> rcases hs' with rfl|rfl
    · rfl
    · exact (hp ⟨hxr,hxs⟩).elim
    · exact (hp ⟨hxs,hxr⟩).elim
    · rfl
  · have hv : v ∈ closure (J.merge s) := by rw [← he]; exact closure_mono (J.merge_contains hrt) hvr
    simp [merge,hvs] at hv
  · have hv : v ∈ closure (J.merge r) := by rw [he]; exact closure_mono (J.merge_contains hst) hvs
    simp [merge,hvr] at hv
  · simpa [merge,hvr,hvs] using he

variable [T2Space M]

theorem degree {x : M} (hx : x ≠ v) :
    (J.result.adjacent x).card = (P.adjacent x).card := by
  rw [J.adjacent_result, Finset.card_image_of_injOn (J.merge_injective hx)]

theorem regular (h : P.Regular B) (hn : v ∉ B) : J.result.Regular B where
  boundary := fun x hx => Finset.mem_erase.mpr ⟨fun he => hn (he ▸ hx),h.boundary hx⟩
  degree x hx := by
    obtain ⟨hn',hm⟩ := Finset.mem_erase.mp hx
    rw [J.degree hn',h.degree x hm]

end Splice

structure Reduced (P : Decomposition M) (B : Set M) : Prop extends P.Regular B where
  minimal : ∀ v ∈ P.cuts, v ∉ B → P.Splice v → False

theorem Regular.reduce [T2Space M] {P : Decomposition M} (h : P.Regular B) :
    ∃ Q : Decomposition M, Q.Reduced B := by
  by_cases hm : ∀ v ∈ P.cuts, v ∉ B → P.Splice v → False
  · exact ⟨P,h,hm⟩
  push Not at hm
  obtain ⟨v,hv,hn,⟨J⟩⟩ := hm
  exact Regular.reduce (J.regular h hn)
termination_by P.cuts.card
decreasing_by exact Finset.card_erase_lt_of_mem hv

end Decomposition

end Wormholes.SmoothOne
