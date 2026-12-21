module

public import Wormholes.SmoothPairingBase
public import Wormholes.SmoothRegularExistence

/-!
# Every compact Hausdorff one-manifold of class C¹ splits into interval and circle components
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

namespace Decomposition
variable [T2Space M] {P : Decomposition M} {B : Set M} {x : M}

omit [T2Space M] in
theorem Regular.other (h : P.Regular B) {v : M} (hv : v ∈ P.cuts) (hn : v ∉ B)
    {r : Set M} (hr : r ∈ P.adjacent v) :
    ∃ s ∈ P.adjacent v, r ≠ s := by
  obtain ⟨t,u,htu,he⟩ := Finset.card_eq_two.mp (h.two hv hn)
  rw [he,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl
  · exact ⟨u,by simp [he],htu⟩
  · exact ⟨t,by simp [he],htu.symm⟩

theorem Reduced.loop_of_internal (h : P.Reduced B) {a : ChartArc M}
    (ha : a.Piece (↑P.cuts)) (hv : a.right ∉ B) (hx : x ∈ closure a.middle) :
    Loop B (connectedComponent x) := by
  have hr : a.right ∈ P.cuts := ha.right
  have hm : a.middle ∈ P.adjacent a.right :=
    P.mem_adjacent.mpr ⟨P.mem_of_piece ha,(ha.cuts_in_closure hr).mpr (Or.inr rfl)⟩
  obtain ⟨s,hs,hn⟩ := h.toRegular.other hr hv hm
  obtain ⟨b,hb,rfl,hj⟩ := starting_arc hr hs
  have he := (h.toRegular.both hr hn hm hs).1
  have hl := h.ends_agree ha hb hn hj.symm hv he
  exact h.toRegular.loop ha hb hn hj.symm hl hx

theorem Reduced.shape (h : P.Reduced B) (x : M) :
    Segment B (connectedComponent x) ∨ Loop B (connectedComponent x) := by
  obtain ⟨r,hr,hx⟩ := h.toRegular.covers x
  obtain ⟨a,ha,rfl⟩ := P.valid _ hr
  by_cases hl : a.left ∈ B
  · by_cases hu : a.right ∈ B
    · exact Or.inl (h.toRegular.segment ha hl hu hx)
    · exact Or.inr (h.loop_of_internal ha hu hx)
  right
  apply h.loop_of_internal ha.reverse
  · rwa [a.reverse_right]
  · rwa [a.reverse_middle]

end Decomposition

theorem component_shape [T2Space M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) 1 M] [CompactSpace M] (x : M) :
    Segment ((𝓡∂ 1).boundary M) (connectedComponent x) ∨
    Loop ((𝓡∂ 1).boundary M) (connectedComponent x) := by
  obtain ⟨_,_,h⟩ := exists_regular_decomposition (∅ : Finset M)
  obtain ⟨_,hq⟩ := h.reduce
  exact hq.shape x

theorem classified (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) 1 M] [CompactSpace M] :
    Classified ((𝓡∂ 1).boundary M) := ⟨component_shape⟩

end Wormholes.SmoothOne
