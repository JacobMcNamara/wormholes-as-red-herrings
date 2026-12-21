module

public import Wormholes.IntervalFork
public import Wormholes.IntervalBoundaryMaps
public import Wormholes.IntervalComposePost

/-!
# Endpoint laws for the left cylinder insertion
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData
open scoped Classical

/-- Insert the ket bordism of the identity beside the continuing identity cylinder. -/
def leftInsert (A : SignedPoints) : IntervalDiagram.IntervalBordism A.pt (Snake.LeftAssociatedTriple A.pt) :=
  ops.insertLeft A (IntervalDiagram.ident A.pt) (IntervalDiagram.ident A.pt) (IntervalDiagram.ident A.pt)

/-- The insertion in pure signed-endpoint coordinates. -/
theorem leftInsert_eq (A : SignedPoints) :
    leftInsert A =
      (IntervalDiagram.pair (IntervalDiagram.ketBordism (frame A) A.pt (IntervalDiagram.ident A.pt))
        (IntervalDiagram.ident A.pt)).transport
          (Signed.pair (Signed.inv (Signed.unitL A.pt)) (Signed.ident (Snake.LeftAssociatedTriple A.pt))) :=
  comp_post_ident (Signed.unitL A.pt)
    (IntervalDiagram.pair (IntervalDiagram.ketBordism (frame A) A.pt (IntervalDiagram.ident A.pt))
      (IntervalDiagram.ident A.pt))

/-- The input continues to the last output, beside the cup with its endpoint signs. -/
theorem left_first (A : SignedPoints) : Snake.First (fun i => -frame A i) (leftInsert A) := by
  rw [leftInsert_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact ⟨rfl, rfl⟩
  · intro i
    refine ⟨rfl, ?_⟩
    dsimp only [IntervalDiagram.transport, IntervalGluingData.transport, IntervalDiagram.pair,
      IntervalDiagram.sum, IntervalGluingData.sum,
      IntervalDiagram.ketBordism, IntervalDiagram.reindex, IntervalDiagram.ketPermutation,
        IntervalDiagram.ident, Signed.pair,
      Signed.inv, Signed.unitL, Signed.withPositiveSigns, Signed.ident, Snake.firstInclusion,
        Snake.secondInclusion]
    simp
  · change (1 : Circles) * 1 = 1
    exact one_mul _

/-- After the local reversal, the input continues to the first output,
and the cup between the last two outputs has the same signed weight. -/
theorem left_last (A : SignedPoints) :
    Snake.Last (fun i => -frame A i)
      (IntervalDiagram.post (ops.exchangeOuterLeft A A.bar) (leftInsert A)) := by
  let v : Signed (A.pt ⊕ Snake.LeftAssociatedTriple A.pt) (A.pt ⊕ Snake.LeftAssociatedTriple A.pt) :=
    Signed.pair (Signed.ident A.pt) (ops.exchangeOuterLeft A A.bar)
  have hf := left_first A
  refine ⟨?_, ?_, ?_⟩
  · intro i
    constructor
    · change ((leftInsert A).gluingData.transport v).mate (v.pointEquiv (.inl i)) =
        v.pointEquiv (.inr (Snake.thirdInclusion i))
      rw [IntervalGluingData.transport_mate, (hf.interval i).1]
    · change ((leftInsert A).gluingData.transport v).weight (v.pointEquiv (.inl i)) = 1
      rw [IntervalGluingData.transport_weight, (hf.interval i).1, (hf.interval i).2]
      rfl
  · intro i
    have he := (hf.cup i).reverse (leftInsert A).valid
      (by simp [Snake.firstInclusion, Snake.secondInclusion])
    constructor
    · change ((leftInsert A).gluingData.transport v).mate (v.pointEquiv (.inr (Snake.secondInclusion i))) =
        v.pointEquiv (.inr (Snake.firstInclusion i))
      rw [IntervalGluingData.transport_mate, he.1]
    · change ((leftInsert A).gluingData.transport v).weight (v.pointEquiv (.inr (Snake.secondInclusion i))) =
        -frame A i
      rw [IntervalGluingData.transport_weight, he.1, he.2]
      change (-1 : ℤˣ) * 1 * (-(-frame A i)) = -frame A i
      simp
  · exact hf.closed

end Wormholes.PinPair.IntervalModel
