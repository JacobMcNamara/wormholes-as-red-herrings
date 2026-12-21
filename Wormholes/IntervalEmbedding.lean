module

public import Wormholes.IntervalGluingData

/-!
# Extending a interval diagram by inactive points
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalGluingData

open scoped Classical

variable {α β γ : Type*}

/-- Extend a diagram along an embedding, fixing all points outside its image
and assigning them unit weight. Closed components are retained. -/
def pad (p : IntervalGluingData α) (e : α ↪ β) : IntervalGluingData β where
  mate x := if hx : x ∈ Set.range e then e (p.mate hx.choose) else x
  weight x := if hx : x ∈ Set.range e then p.weight hx.choose else 1
  closed := p.closed

@[simp] theorem pad_mate (p : IntervalGluingData α) (e : α ↪ β) (x : α) :
    (p.pad e).mate (e x) = e (p.mate x) := by
  have hx : e x ∈ Set.range e := ⟨x,rfl⟩
  change (if hy : e x ∈ Set.range e then e (p.mate hy.choose) else e x) = _
  rw [dite_eq_left hx]
  exact congrArg (fun y => e (p.mate y)) (e.injective hx.choose_spec)

@[simp] theorem pad_weight (p : IntervalGluingData α) (e : α ↪ β) (x : α) :
    (p.pad e).weight (e x) = p.weight x := by
  have hx : e x ∈ Set.range e := ⟨x,rfl⟩
  change (if hy : e x ∈ Set.range e then p.weight hy.choose else 1) = _
  rw [dite_eq_left hx]
  exact congrArg p.weight (e.injective hx.choose_spec)

@[simp] theorem pad_closed (p : IntervalGluingData α) (e : α ↪ β) :
    (p.pad e).closed = p.closed := rfl

theorem pad_mate_out (p : IntervalGluingData α) (e : α ↪ β) {x : β} (hx : x ∉ Set.range e) :
    (p.pad e).mate x = x := by
  change (if hy : x ∈ Set.range e then e (p.mate hy.choose) else x) = x
  rw [dite_eq_right hx]

theorem pad_weight_out (p : IntervalGluingData α) (e : α ↪ β) {x : β} (hx : x ∉ Set.range e) :
    (p.pad e).weight x = 1 := by
  change (if hy : x ∈ Set.range e then p.weight hy.choose else 1) = 1
  rw [dite_eq_right hx]

/-- Adding inactive points preserves validity. -/
theorem Valid.pad {p : IntervalGluingData α} (h : p.Valid) (e : α ↪ β) : (p.pad e).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y,rfl⟩ := hx
      simp only [pad_mate, h.inv y]
    · rw [pad_mate_out p e hx, pad_mate_out p e hx]
  · intro x hf
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y,rfl⟩ := hx
      rw [pad_mate] at hf
      rw [pad_weight]
      exact h.fixed y (e.injective hf)
    · exact pad_weight_out p e hx
  · intro x hn
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y,rfl⟩ := hx
      rw [pad_mate] at hn
      rw [pad_mate, pad_weight, pad_weight]
      exact h.rev y (fun he => hn (congrArg e he))
    · exact (hn (pad_mate_out p e hx)).elim

/-- Padding loses no information about the original diagram. -/
theorem pad_injective (e : α ↪ β) : Function.Injective (fun p : IntervalGluingData α => p.pad e) := by
  intro p q hpq
  apply IntervalGluingData.ext
  · funext x
    apply e.injective
    simpa only [pad_mate] using congrArg (fun r : IntervalGluingData β => r.mate (e x)) hpq
  · funext x
    simpa only [pad_weight] using congrArg (fun r : IntervalGluingData β => r.weight (e x)) hpq
  · exact congrArg (fun r : IntervalGluingData β => r.closed) hpq

/-- Successive extensions agree with extension along the composite embedding. -/
theorem pad_comp (p : IntervalGluingData α) (e : α ↪ β) (f : β ↪ γ) :
    (p.pad e).pad f = p.pad (e.trans f) := by
  apply IntervalGluingData.ext
  · funext x
    by_cases hx : x ∈ Set.range f
    · obtain ⟨y,rfl⟩ := hx
      by_cases hy : y ∈ Set.range e
      · obtain ⟨z,rfl⟩ := hy
        change ((p.pad e).pad f).mate (f (e z)) = (p.pad (e.trans f)).mate ((e.trans f) z)
        rw [pad_mate, pad_mate, pad_mate]
        rfl
      · have hn : f y ∉ Set.range (e.trans f) := by
          rintro ⟨z,hz⟩
          exact hy ⟨z,f.injective hz⟩
        rw [pad_mate, pad_mate_out p e hy, pad_mate_out p (e.trans f) hn]
    · have hn : x ∉ Set.range (e.trans f) := by
        rintro ⟨z,hz⟩
        exact hx ⟨e z,hz⟩
      rw [pad_mate_out (p.pad e) f hx, pad_mate_out p (e.trans f) hn]
  · funext x
    by_cases hx : x ∈ Set.range f
    · obtain ⟨y,rfl⟩ := hx
      by_cases hy : y ∈ Set.range e
      · obtain ⟨z,rfl⟩ := hy
        change ((p.pad e).pad f).weight (f (e z)) = (p.pad (e.trans f)).weight ((e.trans f) z)
        rw [pad_weight, pad_weight, pad_weight]
      · have hn : f y ∉ Set.range (e.trans f) := by
          rintro ⟨z,hz⟩
          exact hy ⟨z,f.injective hz⟩
        rw [pad_weight, pad_weight_out p e hy, pad_weight_out p (e.trans f) hn]
    · have hn : x ∉ Set.range (e.trans f) := by
        rintro ⟨z,hz⟩
        exact hx ⟨e z,hz⟩
      rw [pad_weight_out (p.pad e) f hx, pad_weight_out p (e.trans f) hn]
  · rfl

end Wormholes.PinPair.IntervalGluingData
