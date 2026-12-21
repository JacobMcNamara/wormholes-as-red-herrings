module

public import Wormholes.IntervalEmbedding

/-!
# Extracting exactly the active vertices of a interval diagram

An embedding whose image consists precisely of the non-fixed vertices
identifies a full matching with the original partial matching. The extraction
retains all weights and closed components.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalGluingData

open scoped Classical

variable {α β : Type*} (p : IntervalGluingData β) (e : α ↪ β)
  (h : p.Valid) (hs : ∀ x, p.mate x ≠ x ↔ x ∈ Set.range e)

include h hs

/-- The mate of an embedded active vertex is another embedded active vertex. -/
theorem extract_mate_mem_range (x : α) : p.mate (e x) ∈ Set.range e := by
  apply (hs _).mp
  intro hf
  have hx : p.mate (e x) ≠ e x := (hs _).mpr ⟨x, rfl⟩
  exact hx ((h.inv (e x)).symm.trans hf).symm

/-- Restrict a valid partial matching to an embedding of exactly its active
vertices. No nonemptiness or finiteness assumption is required. -/
def extract : IntervalGluingData α where
  mate x := Classical.choose (p.extract_mate_mem_range e h hs x)
  weight x := p.weight (e x)
  closed := p.closed

@[simp]
theorem extract_mate (x : α) : e ((p.extract e h hs).mate x) = p.mate (e x) :=
  Classical.choose_spec (p.extract_mate_mem_range e h hs x)

@[simp]
theorem extract_weight (x : α) : (p.extract e h hs).weight x = p.weight (e x) := rfl

@[simp]
theorem extract_closed : (p.extract e h hs).closed = p.closed := rfl

/-- Every vertex in the extracted matching is active. -/
theorem full_extract (x : α) : (p.extract e h hs).mate x ≠ x := by
  intro hf
  apply (hs (e x)).mpr ⟨x, rfl⟩
  exact (p.extract_mate e h hs x).symm.trans (congrArg e hf)

/-- Involution and opposite edge weights restrict to the extracted diagram. -/
theorem valid_extract : (p.extract e h hs).Valid where
  inv x := by
    apply e.injective
    rw [extract_mate, extract_mate, h.inv]
  fixed x hx := (p.full_extract e h hs x hx).elim
  rev x _ := by
    change p.weight (e ((p.extract e h hs).mate x)) = -p.weight (e x)
    rw [extract_mate]
    exact h.rev (e x) ((hs _).mpr ⟨x, rfl⟩)

/-- Padding the active restriction recovers the entire diagram, including
the weights at inactive vertices and every closed component. -/
@[simp]
theorem pad_extract : (p.extract e h hs).pad e = p := by
  have hf (x : β) (hx : x ∉ Set.range e) : p.mate x = x := by
    by_contra hn
    exact hx ((hs x).mp hn)
  apply IntervalGluingData.ext
  · funext x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hx
      rw [pad_mate, extract_mate]
    · rw [pad_mate_out _ _ hx]
      exact (hf x hx).symm
  · funext x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hx
      rw [pad_weight, extract_weight]
    · rw [pad_weight_out _ _ hx]
      exact (h.fixed x (hf x hx)).symm
  · rfl

end Wormholes.PinPair.IntervalGluingData
