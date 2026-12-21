module

public import Wormholes.IntervalTriple
public import Wormholes.IntervalEndpointGluingTransport
public import Wormholes.IntervalEndpointGluingUnion
public import Wormholes.IntervalEmbeddingTransport
public import Wormholes.IntervalEmbeddingUnion

/-!
# Associativity without dropping the circles formed at intermediate steps
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
namespace Triple
variable [Finite β] [Finite γ] (h : IntervalBordism γ δ) (g : IntervalBordism β γ) (f : IntervalBordism α β)

omit [Finite γ] in
theorem glue_first :
    (f.gluingData.sum (g.gluingData.sum h.gluingData)).glue (first α β γ δ) =
      ((comp g f).gluingData.sum h.gluingData).pad (left α β γ δ) := by
  rw [first_eq, left, ← IntervalGluingData.pad_comp, IntervalGluingData.pad_sum, comp_pad, IntervalGluingData.pad_refl,
    IntervalGluingData.pad_equiv, ← IntervalGluingData.glue_inl _ _ _ (joins_ready_gluingData g f) h.valid,
    IntervalGluingData.transport_glue _ _ _ ((joins_ready_gluingData g f).inl h.valid)]
  exact congrArg (fun p => IntervalGluingData.glue p _)
    (IntervalGluingData.transport_assoc f.gluingData g.gluingData h.gluingData).symm

omit [Finite β] in
theorem glue_second :
    (f.gluingData.sum (g.gluingData.sum h.gluingData)).glue (second α β γ δ) =
      (f.gluingData.sum (comp h g).gluingData).pad (right α β γ δ) := by
  rw [second_eq, right, IntervalGluingData.pad_sum, comp_pad, IntervalGluingData.pad_refl,
    IntervalGluingData.glue_inr _ _ _ (joins_ready_gluingData h g) f.valid]

omit [Finite β] in
theorem ready_second :
    (f.gluingData.sum (g.gluingData.sum h.gluingData)).Ready (second α β γ δ) := by
  rw [second_eq]
  exact (joins_ready_gluingData h g).inr f.valid

theorem ready_first_after :
    ((f.gluingData.sum (g.gluingData.sum h.gluingData)).glue (second α β γ δ)).Ready (first α β γ δ) := by
  rw [glue_second]
  exact (joins_ready_gluingData (comp h g) f).pad (right α β γ δ)

end Triple

open Triple

/-- The two ways of composing preserve identical matchings, endpoint signs
and multisets of signed closed circles, even when both seams meet one path. -/
theorem comp_assoc [Finite β] [Finite γ] (h : IntervalBordism γ δ) (g : IntervalBordism β γ) (f : IntervalBordism α β) :
    comp (comp h g) f = comp h (comp g f) := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.pad_injective ((outer α β δ).trans (right α β γ δ))
  dsimp only
  rw [comp_pad_into, ← outer_eq, comp_pad_into, ← glue_second, ← glue_first]
  exact IntervalGluingData.glue_comm (ready_second h g f) (ready_first_after h g f)

end IntervalDiagram

end Wormholes.PinPair
