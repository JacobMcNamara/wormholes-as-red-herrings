module

public import Wormholes.IntervalInsert

/-!
# Following a specified interval through a gluing
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

namespace IntervalGluingData

/-- The marked interval starting at x ends at y, with sign a. -/
def Edge (p : IntervalGluingData α) (x y : α) (a : ℤˣ) : Prop := p.mate x = y ∧ p.weight x = a

variable {p : IntervalGluingData α} {x y u v : α} {a b : ℤˣ} {s : SignedEndpointPair α}

theorem Edge.reverse (e : p.Edge x y a) (h : p.Valid) (hn : x ≠ y) :
    p.Edge y x (-a) := by
  have hr := h.rev x (e.1 ▸ hn.symm)
  rw [e.1,e.2] at hr
  exact ⟨h.symm e.1,hr⟩

theorem Edge.keep (e : p.Edge x y a) (hx : s.Away x) (hy : s.Away y) :
    (p.sew s).Edge x y a := by
  simp only [Edge,sew,hx,e.1,e.2,hy.1,hy.2,↓reduceIte,and_self]

theorem Edge.run (e : p.Edge x y a) {L : List (SignedEndpointPair α)}
    (hd : ∀ s ∈ L, s.Away x ∧ s.Away y) : (p.run L).Edge x y a := by
  induction L generalizing p with
  | nil => exact e
  | cons t L ih =>
    obtain ⟨hx,hy⟩ := hd t List.mem_cons_self
    exact ih (e.keep hx hy) (fun s hs => hd s (List.mem_cons_of_mem t hs))

theorem Edge.glue (e : p.Edge x y a) {S : Finset (SignedEndpointPair α)}
    (hd : ∀ s ∈ S, s.Away x ∧ s.Away y) : (p.glue S).Edge x y a :=
  e.run fun t ht => hd t (Finset.mem_toList.mp ht)

theorem Edge.join_left (e : p.Edge x s.leftEndpoint a) (d : p.Edge s.rightEndpoint y b) (hx : s.Away x) :
    (p.sew s).Edge x y (a * s.gluingSign * b) := by
  simp only [Edge,sew,hx,e.1,e.2,d.1,d.2,↓reduceIte,and_self]

theorem Edge.join_right (e : p.Edge x s.rightEndpoint a) (d : p.Edge s.leftEndpoint y b) (hx : s.Away x)
    (hn : s.leftEndpoint ≠ s.rightEndpoint) : (p.sew s).Edge x y (a * (-s.gluingSign) * b) := by
  simp only [Edge,sew,hx,e.1,e.2,d.1,d.2,hn.symm,↓reduceIte,and_self]

theorem unchanged_closed (h : p.Valid) (hx : s.Away x)
    (e : p.mate x = s.leftEndpoint ∨ p.mate x = s.rightEndpoint) : (p.sew s).closed = p.closed := by
  have hne : p.mate s.leftEndpoint ≠ s.rightEndpoint := by
    intro hl
    rcases e with e|e
    · exact hx.2 (h.inj (e.trans (h.symm hl).symm))
    · exact hx.1 (h.inj (e.trans hl.symm))
  simp [sew,extra,hne]

end IntervalGluingData

end Wormholes.PinPair
