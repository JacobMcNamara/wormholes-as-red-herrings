module

public import Wormholes.IntervalFork
public import Wormholes.IntervalBoundaryMaps
public import Wormholes.IntervalComposePost

/-!
# The right cylinder insertion and its reversal
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData
open scoped Classical

def rightInsert (A : SignedPoints) : IntervalDiagram.IntervalBordism A.pt (Snake.RightAssociatedTriple A.pt) :=
  ops.insertRight A (IntervalDiagram.ident A.pt) (IntervalDiagram.ident A.pt) (IntervalDiagram.ident A.pt)

theorem rightInsert_eq (A : SignedPoints) :
    rightInsert A =
      (IntervalDiagram.pair (IntervalDiagram.ident A.pt)
        (IntervalDiagram.ketBordism (frame A) A.pt (IntervalDiagram.ident A.pt))).transport
        (Signed.pair (Signed.inv (Signed.unitR A.pt)) (Signed.ident (Snake.RightAssociatedTriple A.pt))) :=
  comp_post_ident (Signed.unitR A.pt)
    (IntervalDiagram.pair (IntervalDiagram.ident A.pt)
      (IntervalDiagram.ketBordism (frame A) A.pt (IntervalDiagram.ident A.pt)))

theorem rightReverse_eq (A : SignedPoints) :
    ops.exchangeOuterRight A A.bar =
      Signed.comp (Signed.assoc A.pt A.pt A.pt)
        (Signed.comp
          (Signed.pair
            (Signed.comp (Signed.swap A.pt A.pt)
              (Signed.pair (Signed.ident A.pt) (Signed.twist A.pt)))
            (Signed.ident A.pt))
          (Signed.swap A.pt (A.pt ⊕ A.pt))) := rfl

theorem right_last (A : SignedPoints) :
    Snake.Last (fun i => -frame A i) (Snake.rebracket (rightInsert A)) := by
  rw [rightInsert_eq]
  refine ⟨?_,?_,?_⟩
  · intro i
    refine ⟨rfl,?_⟩
    simp [Snake.rebracket, IntervalDiagram.post, IntervalDiagram.transport, IntervalDiagram.pair,
      IntervalGluingData.transport, IntervalGluingData.sum, Signed.pair, Signed.inv, Signed.unitR,
      Signed.ident, Signed.reassoc, Signed.withPositiveSigns, IntervalDiagram.ident, Equiv.sumSumSumComm]
  · intro i
    refine ⟨rfl,?_⟩
    simp [Snake.rebracket, Snake.secondInclusion, IntervalDiagram.post, IntervalDiagram.transport,
      IntervalDiagram.pair,
      IntervalGluingData.transport, IntervalGluingData.sum, Signed.pair, Signed.inv, Signed.unitR,
      Signed.ident, Signed.reassoc, Signed.withPositiveSigns, IntervalDiagram.ident, Equiv.sumSumSumComm,
      IntervalDiagram.ketBordism, IntervalDiagram.reindex, IntervalDiagram.ketPermutation]
  · exact one_mul _

theorem right_first (A : SignedPoints) :
    Snake.First (fun i => -frame A i)
      (Snake.rebracket (IntervalDiagram.post (ops.exchangeOuterRight A A.bar) (rightInsert A))) := by
  rw [rightReverse_eq, rightInsert_eq]
  refine ⟨?_,?_,?_⟩
  · intro i
    exact ⟨rfl,rfl⟩
  · intro i
    refine ⟨rfl,?_⟩
    change (1 : ℤˣ) * ((-1) * (1 * (1 * (frame A i * 1 * 1)))) = -frame A i
    simp
  · exact one_mul _

end Wormholes.PinPair.IntervalModel
