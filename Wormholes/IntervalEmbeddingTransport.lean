module

public import Wormholes.IntervalEmbedding
public import Wormholes.IntervalTransport

/-!
# Transport through a padded diagram

The signs on newly added points are arbitrary. Each such point is fixed,
so its two contributions to the transported weight cancel.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalGluingData

open SignModel

variable {α β γ δ : Type*} (p : IntervalGluingData α)

theorem pad_transport (e : α ↪ β) (g : Signed β δ) (f : Signed α γ) (d : γ ↪ δ)
    (he : ∀ x, g.pointEquiv (e x) = d (f.pointEquiv x)) (hw : ∀ x, g.weight (e x) = f.weight x) :
    (p.pad e).transport g = (p.transport f).pad d := by
  have outside {x : β} (hx : x ∉ Set.range e) : g.pointEquiv x ∉ Set.range d := by
    rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := f.pointEquiv.surjective y
    exact hx ⟨z, g.pointEquiv.injective ((he z).trans hy)⟩
  apply IntervalGluingData.ext
  · funext y
    obtain ⟨x, rfl⟩ := g.pointEquiv.surjective y
    rw [transport_mate]
    by_cases hx : x ∈ Set.range e
    · obtain ⟨z, rfl⟩ := hx
      rw [pad_mate, he, he, pad_mate, transport_mate]
    · rw [pad_mate_out p e hx, pad_mate_out _ d (outside hx)]
  · funext y
    obtain ⟨x, rfl⟩ := g.pointEquiv.surjective y
    rw [transport_weight]
    by_cases hx : x ∈ Set.range e
    · obtain ⟨z, rfl⟩ := hx
      rw [pad_mate, pad_weight, hw, hw, he, pad_weight, transport_weight]
    · rw [pad_mate_out p e hx, pad_weight_out p e hx, Int.units_mul_self, one_mul,
        pad_weight_out _ d (outside hx)]
  · rfl

/-- An equivalence adds no inactive points. -/
theorem pad_equiv (e : α ≃ β) : p.pad e.toEmbedding = p.transport (Signed.withPositiveSigns e) := by
  apply IntervalGluingData.ext
  · funext y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (p.pad_mate e.toEmbedding x).trans (p.transport_mate (Signed.withPositiveSigns e) x).symm
  · funext y
    obtain ⟨x, rfl⟩ := e.surjective y
    refine (p.pad_weight e.toEmbedding x).trans ?_
    simpa only [Signed.withPositiveSigns_weight, Signed.withPositiveSigns_pointEquiv, one_mul] using (p.transport_weight
      (Signed.withPositiveSigns e) x).symm
  · rfl

@[simp] theorem pad_refl : p.pad (Function.Embedding.refl α) = p :=
  (p.pad_equiv (Equiv.refl α)).trans p.transport_ident

end Wormholes.PinPair.IntervalGluingData
