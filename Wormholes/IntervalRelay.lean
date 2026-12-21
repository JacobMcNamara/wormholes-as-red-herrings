module

public import Wormholes.IntervalGluingData

/-!
# Continuing a tracked endpoint through a fresh interval
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalGluingData

open scoped Classical

variable {α β : Type*}

/-- A map identifies a interval diagram with a matching and weights inside
another carrier. Closed components are deliberately not part of tracking. -/
structure Tracks (p : IntervalGluingData β) (q : IntervalGluingData α) (e : α → β) : Prop where
  inj : Function.Injective e
  mate : ∀ x, p.mate (e x) = e (q.mate x)
  preservesWeight : ∀ x, p.weight (e x) = q.weight x

variable {p : IntervalGluingData β} {q : IntervalGluingData α} {e : α → β}

/-- Relaying one tracked endpoint through a fresh unit interval replaces
that endpoint by the far end, preserving its matching and directional weight. -/
theorem Tracks.relay [DecidableEq α] (h : p.Tracks q e) (u : α) (v z : β)
    (hv : v ∉ Set.range e) (hz : z ∉ Set.range e)
    (hm : p.mate v = z) (hw : p.weight v = 1)
    (hp : p.Valid) (_hq : q.Valid) (ha : ∀ x, q.mate x ≠ x) (hn : v ≠ z) :
    (p.sew ⟨e u, v, 1⟩).Tracks q (Function.update e u z) := by
  have hve (x : α) : e x ≠ v := fun he => hv ⟨x, he⟩
  have hze (x : α) : z ≠ e x := fun he => hz ⟨x, he.symm⟩
  have hmz : p.mate z = v := hp.symm hm
  have hwz : p.weight z = -1 := by
    have hh := hp.rev v (by rw [hm]; exact hn.symm)
    simpa only [hm, hw] using hh
  refine ⟨?_, ?_, ?_⟩
  · intro x y he
    by_cases hx : x = u
    · subst x
      by_cases hy : y = u
      · exact hy.symm
      · have hh : z = e y := by
          simpa only [Function.update_self, Function.update_of_ne hy] using he
        exact (hze y hh).elim
    · by_cases hy : y = u
      · subst y
        have hh : e x = z := by
          simpa only [Function.update_self, Function.update_of_ne hx] using he
        exact (hze x hh.symm).elim
      · apply h.inj
        simpa only [Function.update_of_ne hx, Function.update_of_ne hy] using he
  · intro x
    by_cases hx : x = u
    · subst x
      simp [sew, SignedEndpointPair.Away, hze u, hn.symm, hmz, (hve u).symm,
        h.mate, Function.update_of_ne (ha u)]
    · by_cases hmx : q.mate x = u
      · simp [sew, SignedEndpointPair.Away, h.inj.eq_iff, hx,
          hve x, h.mate, hmx, hm]
      · simp [sew,
          SignedEndpointPair.Away, h.inj.eq_iff, hx, hve x, h.mate, hmx, hve (q.mate x)]
  · intro x
    by_cases hx : x = u
    · subst x
      simp [sew, SignedEndpointPair.Away, hze u, hn.symm, hmz, (hve u).symm, hwz, h.preservesWeight]
    · by_cases hmx : q.mate x = u
      · simp [sew, SignedEndpointPair.Away, h.inj.eq_iff, hx,
          hve x, h.mate, hmx, h.preservesWeight, hw]
      · simp [sew, SignedEndpointPair.Away, h.inj.eq_iff, hx,
          hve x, h.mate, hmx, hve (q.mate x), h.preservesWeight]

/-- A continuation seam from a tracked point to a fresh point cannot close
an interval, so it leaves all existing closed components unchanged. -/
theorem Tracks.relay_closed (h : p.Tracks q e) (u : α) (v : β)
    (hv : v ∉ Set.range e) :
    (p.sew ⟨e u, v, 1⟩).closed = p.closed := by
  have hn : e (q.mate u) ≠ v := fun he => hv ⟨q.mate u, he⟩
  simp [sew, extra, h.mate, hn]

end Wormholes.PinPair.IntervalGluingData
