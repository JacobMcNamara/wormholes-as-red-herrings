module

public import Wormholes.IntervalDaggerTensor
public import Wormholes.IntervalPointTraces
public import Wormholes.IntervalInterchange

/-!
# Closed-component pairings of interval bordisms and their tensor products

The pairing records the sign of the partition function of the circles in a dagger composite.
Its definition also permits arbitrary input boundaries; no finiteness
or emptiness assumption on those inputs is needed for the tensor law.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalDiagram
open SignModel
open scoped Classical
variable {ι κ α β : Type*}

/-- The sign of the partition function of the closed components of a dagger composite. -/
def gram [Finite α] (f g : IntervalBordism ι α) : ℤ :=
  (comp f.dag g).gluingData.closed.partitionSign

/-- The pairing can be evaluated directly in the full composition ambient space. -/
theorem gram_glue [Finite α] (f g : IntervalBordism ι α) :
    gram f g = ((g.gluingData.sum f.dag.gluingData).glue (joins ι α ι)).closed.partitionSign := by
  unfold gram
  rw [← IntervalGluingData.pad_closed _ (outer ι α ι), comp_pad]

/-- Tensor products multiply the two closed-component pairings. -/
theorem gram_pair [Finite α] [Finite β]
    (f g : IntervalBordism ι α) (u v : IntervalBordism κ β) :
    gram (pair f u) (pair g v) = gram f g * gram u v := by
  unfold gram
  rw [dag_pair, ← interchange]
  simp only [pair_gluingData, IntervalGluingData.transport_closed, IntervalGluingData.sum_closed, Circles.partitionSign_mul]

/-- Interchanging the two interval bordisms preserves the partition function of the closed components. -/
theorem gram_symm [Finite α] (f g : IntervalBordism ι α) : gram f g = gram g f := by
  have h := congrArg (fun p : IntervalBordism ι ι => p.gluingData.closed.partitionSign) (dag_comp f.dag g)
  simpa only [gram, dag_gluingData, IntervalGluingData.transport_closed, IntervalGluingData.reflect_closed, dag_dag] using h

/-- With empty input boundaries, swapping the outputs exchanges the two factors. -/
theorem post_swap_pair [IsEmpty ι] (f u : IntervalBordism ι α) :
    post (Signed.swap α α) (pair f u) = pair u f := by
  have he : Signed.swap ι ι = Signed.ident (ι ⊕ ι) := by
    apply Signed.ext
    · exact Equiv.ext (fun x => isEmptyElim x)
    · rfl
  unfold post
  simpa only [he] using pair_swap f u

end Wormholes.PinPair.IntervalDiagram
