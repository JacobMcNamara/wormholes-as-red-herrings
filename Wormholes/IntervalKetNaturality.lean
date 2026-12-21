module

public import Wormholes.IntervalKetPermutation

/-!
# Naturality of the ket bordism for arbitrary intervening interval diagrams
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
open Triple Natural
variable [Finite β] [Finite γ]

namespace Natural

theorem layout_joins (u : α → ℤˣ) (v : β → ℤˣ) (γ δ : Type*) [Finite γ] :
    ((second α β γ δ) ∪ (first α β γ δ).image SignedEndpointPair.flip).image
      (fun s => s.transport (layout u v γ δ)) = joins Empty (γ ⊕ β) (δ ⊕ α) := by
  simp only [first, second, joins, Finset.image_union, Finset.image_image,
    Function.comp_def, layout_second, layout_first]
  ext s
  simp only [Finset.mem_union, Finset.mem_image, mem_points, true_and]
  constructor
  · rintro (⟨x,hx⟩ | ⟨x,hx⟩)
    · exact ⟨.inl x,hx⟩
    · exact ⟨.inr x,hx⟩
  · rintro ⟨x|x,hx⟩
    · exact Or.inl ⟨x,hx⟩
    · exact Or.inr ⟨x,hx⟩

theorem triple_glue (f : IntervalBordism α β) (g : IntervalBordism γ δ) (b : IntervalBordism β γ) :
    (comp (comp g b) f).gluingData.pad (ends α β γ δ) =
      (f.gluingData.sum (b.gluingData.sum g.gluingData)).glue
        (second α β γ δ ∪ (first α β γ δ).image SignedEndpointPair.flip) := by
  have h := ready_second g b f
  have k := ready_first_after g b f
  rw [IntervalGluingData.glue_union h k.flip, IntervalGluingData.glue_flip _ _ k,
    ends, comp_pad_into, glue_second]
  rfl

end Natural

theorem ketBordism_natural (u : α → ℤˣ) (v : β → ℤˣ) (f : IntervalBordism α β) (g : IntervalBordism γ δ) (b : IntervalBordism β γ) :
    comp (g.pair (conjugateBordism u v f).dag) (ketBordism v γ b) =
      ketBordism u δ (comp (comp g b) f) := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.pad_injective (outer Empty (γ ⊕ β) (δ ⊕ α))
  dsimp only
  have hr := (ready_second g b f).union (ready_first_after g b f).flip
  rw [comp_pad, ketBordism_apply u _ , transport_gluingData,
    ← IntervalGluingData.pad_transport _ _ (layout u v γ δ) _ _ (layout_ends u v γ δ) (layout_weight u v γ δ),
    triple_glue, IntervalGluingData.transport_glue _ _ _ hr, layout_sum, layout_joins]

end IntervalDiagram

end Wormholes.PinPair
