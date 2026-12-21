module

public import Wormholes.IntervalComposition
public import Wormholes.IntervalEmbeddingTransport
public import Wormholes.IntervalEndpointGluingTransport

/-!
# Naturality of composition of interval bordisms

The same signed change of labels is used on the two copies of the
common boundary. Its signs cancel on each seam. The exterior signs
give precisely the induced transport on the composite.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalDiagram

open SignModel
open scoped Classical

variable {α β γ α' β' γ' : Type*}

theorem transport_middle (u : Signed α α') (v : Signed β β') (w : Signed γ γ') (b : β) :
    (middle α γ b).transport (Signed.pair (Signed.pair u v) (Signed.pair v w)) =
      middle α' γ' (v.pointEquiv b) := by
  apply SignedEndpointPair.ext
  · rfl
  · rfl
  · change v.weight b * v.weight b * 1 = 1
    rw [Int.units_mul_self, one_mul]

variable [Finite β] [Finite β']

theorem transport_joins (u : Signed α α') (v : Signed β β') (w : Signed γ γ') :
    (joins α β γ).image
      (fun s => s.transport (Signed.pair (Signed.pair u v) (Signed.pair v w))) =
      joins α' β' γ' := by
  ext s
  simp only [joins, Finset.image_image, Function.comp_apply, Finset.mem_image,
    mem_points, true_and, transport_middle]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨v.pointEquiv b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨v.pointEquiv.symm b, by rw [Equiv.apply_symm_apply]⟩

/-- Composition is equivariant for independent signed boundary changes
at all three objects. -/
theorem transport_compose (g : IntervalBordism β γ) (f : IntervalBordism α β)
    (u : Signed α α') (v : Signed β β') (w : Signed γ γ') :
    (comp g f).transport (Signed.pair u w) =
      comp (g.transport (Signed.pair v w)) (f.transport (Signed.pair u v)) := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.pad_injective (outer α' β' γ')
  dsimp only
  let h := Signed.pair (Signed.pair u v) (Signed.pair v w)
  have he : ∀ x, h.pointEquiv (outer α β γ x) = outer α' β' γ' ((Signed.pair u w).pointEquiv x) := by
    rintro (a | c) <;> rfl
  have hw : ∀ x, h.weight (outer α β γ x) = (Signed.pair u w).weight x := by
    rintro (a | c) <;> rfl
  rw [transport_gluingData, ← (comp g f).gluingData.pad_transport (outer α β γ) h
    (Signed.pair u w) (outer α' β' γ') he hw, comp_pad, comp_pad,
    IntervalGluingData.transport_glue (f.gluingData.sum g.gluingData) _ h (joins_ready g f),
      transport_gluingData, transport_gluingData]
  unfold h
  rw [transport_joins, IntervalGluingData.transport_pair]

end Wormholes.PinPair.IntervalDiagram
