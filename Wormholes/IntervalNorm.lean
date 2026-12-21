module

public import Wormholes.IntervalNormDouble
public import Wormholes.IntervalPartitionSign
public import Wormholes.IntervalReflectionTrace

/-!
# The diagonal reflection pairing of a complete interval matching
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalDiagram

open SignModel
open scoped Classical
variable {α : Type*}

namespace Norm

def left (α : Type*) : Signed (Empty ⊕ α) α := Signed.withPositiveSigns (Equiv.emptySum Empty α)
def right (α : Type*) : Signed (α ⊕ Empty) α := Signed.withPositiveSigns (Equiv.sumEmpty α Empty)
def carrier (α : Type*) : Signed ((Empty ⊕ α) ⊕ (α ⊕ Empty)) (α ⊕ α) :=
  Signed.pair (left α) (right α)

theorem carrier_sum (f : IntervalBordism Empty α) :
    (f.gluingData.sum f.dag.gluingData).transport (carrier α) =
      (f.transport (left α)).gluingData.sum (f.transport (left α)).gluingData.reflect := by
  have he : Signed.comp (right α) (Signed.swap Empty α) = left α := by
    apply Signed.ext
    · apply Equiv.ext
      rintro (x | x)
      · exact isEmptyElim x
      · rfl
    · funext x
      simp [left, right, Signed.comp, Signed.swap]
  rw [carrier, IntervalGluingData.transport_pair, dag_gluingData, ← IntervalGluingData.transport_comp, he,
    ← IntervalGluingData.reflect_transport]
  rfl

theorem carrier_middle (x : α) :
    (middle Empty Empty x).transport (carrier α) = cross x := by
  apply SignedEndpointPair.ext
  · rfl
  · rfl
  · exact one_mul 1

theorem carrier_joins [Finite α] :
    (joins Empty α Empty).image (fun s => s.transport (carrier α)) =
      (points α).image cross := by
  simp only [joins, Finset.image_image, Function.comp_def, carrier_middle]

theorem closed_partitionSign [Finite α] (f : IntervalBordism Empty α) :
    (closed (comp f.dag f)).partitionSign = f.gluingData.closed.partitionSign ^ 2 := by
  rw [closed_through]
  have h := IntervalGluingData.transport_glue (f.gluingData.sum f.dag.gluingData) (joins Empty α Empty)
    (carrier α) (joins_ready f.dag f)
  rw [carrier_joins, carrier_sum] at h
  have hc := congrArg (fun p => p.closed.partitionSign) h
  rw [IntervalGluingData.transport_closed] at hc
  exact hc.trans (partitionSign (f.transport (left α)) (points α))

end Norm

theorem norm_partitionSign [Finite α] (f : IntervalBordism Empty α) :
    (closed (comp f.dag f)).partitionSign = 1 := by
  rw [Norm.closed_partitionSign, Circles.partitionSign_sq]

end Wormholes.PinPair.IntervalDiagram
