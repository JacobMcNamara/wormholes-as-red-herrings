module

public import Wormholes.IntervalKetBordism

/-!
# The reflection pairing from ket bordisms and from the ordinary trace
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
variable [Finite α] [Finite β]

/-- The seams at the conjugate boundary of the ket bordism need to be read backwards.
Both of their ends acquire the same frame change. -/
theorem shift_joins (u : α → ℤˣ) (β : Type*) [Finite β] :
    (joins α β α ∪ (lastJoins α β (-1)).image SignedEndpointPair.flip).image
      (fun s => s.transport (shift u β)) = joins Empty (β ⊕ α) Empty := by
  simp only [joins, lastJoins, loops, Finset.image_union, Finset.image_image,
    Function.comp_def, shift_middle, shift_last]
  ext s
  simp only [Finset.mem_union, Finset.mem_image, mem_points, true_and]
  constructor
  · rintro (⟨x,hx⟩ | ⟨x,hx⟩)
    · exact ⟨.inl x,hx⟩
    · exact ⟨.inr x,hx⟩
  · rintro ⟨x|x,hx⟩
    · exact Or.inl ⟨x,hx⟩
    · exact Or.inr ⟨x,hx⟩

omit [Finite β] in
theorem closed_through (f : IntervalBordism Empty α) (g : IntervalBordism α Empty) :
    closed (comp g f) =
      ((f.gluingData.sum g.gluingData).glue (joins Empty α Empty)).closed :=
  congrArg IntervalGluingData.closed (comp_pad g f)

theorem ketBordism_pairing (u : α → ℤˣ) (f g : IntervalBordism α β) :
    closed (comp (ketBordism u β f).dag (ketBordism u β g)) = trace (-1) (comp f.dag g) := by
  have h := joins_ready_gluingData f.dag g
  have k := last_ready (-1) f.dag g
  have he := IntervalGluingData.transport_glue _ _ (shift u β) (h.union k.flip)
  rw [shift_joins, shift_sum] at he
  rw [closed_through, ← he, IntervalGluingData.transport_closed, trace_comp,
    IntervalGluingData.glue_union h k.flip, IntervalGluingData.glue_flip _ _ k, IntervalGluingData.glue_union h k]

end IntervalDiagram

end Wormholes.PinPair
