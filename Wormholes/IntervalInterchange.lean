module

public import Wormholes.IntervalInterchangeRaw
public import Wormholes.IntervalInterchangeLayout
public import Wormholes.IntervalEmbeddingTransport
public import Wormholes.IntervalEmbeddingUnion

/-!
# Interchange for interval diagrams

Both orders of tensoring and composing are compared in one endpoint
space retaining all copies of the glued boundaries. Independent gluing
and signed transport preserve the full multiset of closed circles.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalDiagram
open SignModel
open scoped Classical
variable {α β γ δ ε ζ : Type*}

namespace Interchange

variable (g : IntervalBordism β γ) (f : IntervalBordism α β) (j : IntervalBordism ε ζ) (i : IntervalBordism δ ε)

/-- Regroup the four original diagrams into the two tensor factors of a composition. -/
theorem gluingData_shuffle :
    ((f.gluingData.sum g.gluingData).sum (i.gluingData.sum j.gluingData)).transport (shuffle α β γ δ ε ζ) =
      (pair f i).gluingData.sum (pair g j).gluingData := by
  rw [shuffle, IntervalGluingData.transport_comp, IntervalGluingData.transport_shuffle, IntervalGluingData.transport_pair]
  rfl

variable [Finite β] [Finite ε]

/-- All the seams from the two independent compositions form one ready family. -/
theorem gluingData_ready :
    ((f.gluingData.sum g.gluingData).sum (i.gluingData.sum j.gluingData)).Ready
      (first α β γ δ ε ζ ∪ second α β γ δ ε ζ) :=
  (joins_ready_gluingData g f).sum (joins_ready_gluingData j i)

/-- Before regrouping, the two independent compositions are the combined gluing. -/
theorem gluingData_glue :
    ((f.gluingData.sum g.gluingData).sum (i.gluingData.sum j.gluingData)).glue
        (first α β γ δ ε ζ ∪ second α β γ δ ε ζ) =
      ((comp g f).gluingData.sum (comp j i).gluingData).pad (outer α β γ δ ε ζ) := by
  rw [outer, IntervalGluingData.pad_sum, comp_pad, comp_pad, first, second,
    IntervalGluingData.glue_sum _ _ _ _ (joins_ready_gluingData g f) (joins_ready_gluingData j i)]

end Interchange

/-- Tensor product and composition satisfy interchange, retaining all closed circles. -/
theorem interchange [Finite β] [Finite ε]
    (g : IntervalBordism β γ) (f : IntervalBordism α β) (j : IntervalBordism ε ζ) (i : IntervalBordism δ ε) :
    pair (comp g f) (comp j i) = comp (pair g j) (pair f i) := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.pad_injective (outer (α ⊕ δ) (β ⊕ ε) (γ ⊕ ζ))
  dsimp only
  rw [pair_gluingData, comp_pad]
  rw [← ((comp g f).gluingData.sum (comp j i).gluingData).pad_transport
    (Interchange.outer α β γ δ ε ζ) (Interchange.shuffle α β γ δ ε ζ)
    (Signed.withPositiveSigns (Equiv.sumSumSumComm α γ δ ζ))
    (outer (α ⊕ δ) (β ⊕ ε) (γ ⊕ ζ))
    (Interchange.outer_natural α β γ δ ε ζ)
    (fun x => Interchange.shuffle_weight α β γ δ ε ζ _)]
  rw [← Interchange.gluingData_glue g f j i,
    IntervalGluingData.transport_glue _ _ _ (Interchange.gluingData_ready g f j i),
    Interchange.joins_image, Interchange.gluingData_shuffle]

end Wormholes.PinPair.IntervalDiagram
