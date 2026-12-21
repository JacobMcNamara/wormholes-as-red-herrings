module

public import Wormholes.IntervalEmbedding
public import Wormholes.IntervalUnion

/-!
# Padding disjoint unions of interval diagrams
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalGluingData

open scoped Classical

variable {α β γ δ : Type*}

/-- Extending the two endpoint sets independently commutes with disjoint union. -/
theorem pad_sum (p : IntervalGluingData α) (q : IntervalGluingData β) (e : α ↪ γ) (f : β ↪ δ) :
    (p.sum q).pad (Function.Embedding.sumMap e f) = (p.pad e).sum (q.pad f) := by
  have hi {x : γ} (hx : x ∉ Set.range e) :
      Sum.inl x ∉ Set.range (Function.Embedding.sumMap e f) := by
    rintro ⟨y,hy⟩
    cases y with
    | inl y => exact hx ⟨y,Sum.inl.inj hy⟩
    | inr y => cases hy
  have hj {x : δ} (hx : x ∉ Set.range f) :
      Sum.inr x ∉ Set.range (Function.Embedding.sumMap e f) := by
    rintro ⟨y,hy⟩
    cases y with
    | inl y => cases hy
    | inr y => exact hx ⟨y,Sum.inr.inj hy⟩
  apply IntervalGluingData.ext
  · funext x
    cases x with
    | inl x =>
      by_cases hx : x ∈ Set.range e
      · obtain ⟨y,rfl⟩ := hx
        change ((p.sum q).pad (e.sumMap f)).mate ((e.sumMap f) (.inl y)) =
          .inl ((p.pad e).mate (e y))
        rw [pad_mate, pad_mate]
        rfl
      · rw [pad_mate_out _ _ (hi hx), sum_mate_inl, pad_mate_out p e hx]
    | inr x =>
      by_cases hx : x ∈ Set.range f
      · obtain ⟨y,rfl⟩ := hx
        change ((p.sum q).pad (e.sumMap f)).mate ((e.sumMap f) (.inr y)) =
          .inr ((q.pad f).mate (f y))
        rw [pad_mate, pad_mate]
        rfl
      · rw [pad_mate_out _ _ (hj hx), sum_mate_inr, pad_mate_out q f hx]
  · funext x
    cases x with
    | inl x =>
      by_cases hx : x ∈ Set.range e
      · obtain ⟨y,rfl⟩ := hx
        change ((p.sum q).pad (e.sumMap f)).weight ((e.sumMap f) (.inl y)) =
          (p.pad e).weight (e y)
        rw [pad_weight, pad_weight]
        rfl
      · rw [pad_weight_out _ _ (hi hx), sum_weight_inl, pad_weight_out p e hx]
    | inr x =>
      by_cases hx : x ∈ Set.range f
      · obtain ⟨y,rfl⟩ := hx
        change ((p.sum q).pad (e.sumMap f)).weight ((e.sumMap f) (.inr y)) =
          (q.pad f).weight (f y)
        rw [pad_weight, pad_weight]
        rfl
      · rw [pad_weight_out _ _ (hj hx), sum_weight_inr, pad_weight_out q f hx]
  · rfl

end Wormholes.PinPair.IntervalGluingData
