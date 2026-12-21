module

public import Wormholes.DiagramJoin

/-!
# The upper diagram spaces after a join

Every generator of an upper space either factors through another upper
object or is the product of the adjoint of a rectangular map with a
second rectangular map. These two cases characterize containment in a
given submodule.
-/

@[expose] public noncomputable section

open Matrix

namespace Wormholes.MatrixDiagrams.Link

universe u v

variable {ι κ : Type*} {E : ι → Type u} {C : ι → Type v}
  {E' : κ → Type u} {C' : κ → Type v}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)]
  [∀ j, Fintype (E' j)] [∀ j, Fintype (C' j)]
  {diagrams : MatrixDiagrams E C} {diagrams' : MatrixDiagrams E' C'}
  (L : diagrams.Link diagrams') (i j : κ) (s : Submodule ℂ (MatrixPair E' C' i j))

theorem top_le (h : diagrams'.hom i j ≤ s)
    (hcross : ∀ k, ∀ a ∈ L.maps k i, ∀ b ∈ L.maps k j, (a.1ᴴ * b.1, a.2ᴴ * b.2) ∈ s) :
    L.diagrams.hom (.inr i) (.inr j) ≤ s := by
  change Submodule.span ℂ (through L.generators (.inr i) (.inr j)) ≤ s
  apply Submodule.span_le.mpr
  rintro p ⟨k, a, ha, b, hb, rfl⟩
  change L.Down _ _ _ at ha hb
  cases ha with
  | top a ha =>
    cases hb with
    | top b hb => exact h (diagrams'.comp _ b (diagrams'.dagger a ha) hb)
  | map a ha =>
    cases hb with
    | map b hb => exact hcross _ a ha b hb

theorem top_le_iff :
    L.diagrams.hom (.inr i) (.inr j) ≤ s ↔
      diagrams'.hom i j ≤ s ∧
      ∀ k, ∀ a ∈ L.maps k i, ∀ b ∈ L.maps k j, (a.1ᴴ * b.1, a.2ᴴ * b.2) ∈ s := by
  constructor
  · intro h
    refine ⟨fun a ha => h (L.top_mem a ha), ?_⟩
    intro k a ha b hb
    exact h (L.diagrams.comp _ _ (L.diagrams.dagger _ (L.map_mem a ha)) (L.map_mem b hb))
  · exact fun h => L.top_le i j s h.1 h.2

end Wormholes.MatrixDiagrams.Link
