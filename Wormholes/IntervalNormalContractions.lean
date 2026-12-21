module

public import Wormholes.IntervalNormalConjugationLaws

/-!
# The two cylinder contractions for conjugation using the outward normal
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData
open scoped Classical

def normalLeftInsert (A : SignedPoints) : IntervalDiagram.IntervalBordism A.pt (Snake.LeftAssociatedTriple
    A.pt) :=
  normalOps.insertLeft A (IntervalDiagram.ident A.pt) (IntervalDiagram.ident A.pt) (IntervalDiagram.ident A.pt)

theorem normalLeftInsert_eq (A : SignedPoints) :
    normalLeftInsert A =
      (IntervalDiagram.pair (IntervalDiagram.ketBordism A.normalSign A.pt (IntervalDiagram.ident A.pt))
        (IntervalDiagram.ident A.pt)).transport
          (Signed.pair (Signed.inv (Signed.unitL A.pt)) (Signed.ident (Snake.LeftAssociatedTriple A.pt))) :=
  comp_post_ident (Signed.unitL A.pt)
    (IntervalDiagram.pair (IntervalDiagram.ketBordism A.normalSign A.pt (IntervalDiagram.ident A.pt))
      (IntervalDiagram.ident A.pt))

theorem normalLeftFirst (A : SignedPoints) : Snake.First (fun i => -A.normalSign i) (normalLeftInsert A) := by
  rw [normalLeftInsert_eq]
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

theorem normalLeftLast (A : SignedPoints) :
    Snake.Last (fun i => -A.normalSign i)
      (IntervalDiagram.post (normalOps.exchangeOuterLeft A A.bar) (normalLeftInsert A)) := by
  let v : Signed (A.pt ⊕ Snake.LeftAssociatedTriple A.pt) (A.pt ⊕ Snake.LeftAssociatedTriple A.pt) :=
    Signed.pair (Signed.ident A.pt) (normalOps.exchangeOuterLeft A A.bar)
  have hf := normalLeftFirst A
  refine ⟨?_, ?_, ?_⟩
  · intro i
    constructor
    · change ((normalLeftInsert A).gluingData.transport v).mate (v.pointEquiv (.inl i)) =
        v.pointEquiv (.inr (Snake.thirdInclusion i))
      rw [IntervalGluingData.transport_mate, (hf.interval i).1]
    · change ((normalLeftInsert A).gluingData.transport v).weight (v.pointEquiv (.inl i)) = 1
      rw [IntervalGluingData.transport_weight, (hf.interval i).1, (hf.interval i).2]
      rfl
  · intro i
    have he := (hf.cup i).reverse (normalLeftInsert A).valid (by simp [Snake.firstInclusion, Snake.secondInclusion])
    constructor
    · change ((normalLeftInsert A).gluingData.transport v).mate (v.pointEquiv (.inr (Snake.secondInclusion i))) =
        v.pointEquiv (.inr (Snake.firstInclusion i))
      rw [IntervalGluingData.transport_mate, he.1]
    · change ((normalLeftInsert A).gluingData.transport v).weight (v.pointEquiv (.inr (Snake.secondInclusion
        i))) = -A.normalSign i
      rw [IntervalGluingData.transport_weight, he.1, he.2]
      change (-1 : ℤˣ) * 1 * (-(-A.normalSign i)) = -A.normalSign i
      simp
  · exact hf.closed

def normalRightInsert (A : SignedPoints) : IntervalDiagram.IntervalBordism A.pt (Snake.RightAssociatedTriple
    A.pt) :=
  normalOps.insertRight A (IntervalDiagram.ident A.pt) (IntervalDiagram.ident A.pt) (IntervalDiagram.ident A.pt)

theorem normalRightInsert_eq (A : SignedPoints) :
    normalRightInsert A =
      (IntervalDiagram.pair (IntervalDiagram.ident A.pt)
        (IntervalDiagram.ketBordism A.normalSign A.pt (IntervalDiagram.ident A.pt))).transport
        (Signed.pair (Signed.inv (Signed.unitR A.pt)) (Signed.ident (Snake.RightAssociatedTriple A.pt))) :=
  comp_post_ident (Signed.unitR A.pt)
    (IntervalDiagram.pair (IntervalDiagram.ident A.pt) (IntervalDiagram.ketBordism A.normalSign A.pt
      (IntervalDiagram.ident A.pt)))

theorem normalRightReverse_eq (A : SignedPoints) :
    normalOps.exchangeOuterRight A A.bar =
      Signed.comp (Signed.assoc A.pt A.pt A.pt)
        (Signed.comp
          (Signed.pair
            (Signed.comp (Signed.swap A.pt A.pt)
              (Signed.pair (Signed.ident A.pt) (Signed.twist A.pt)))
            (Signed.ident A.pt))
          (Signed.swap A.pt (A.pt ⊕ A.pt))) := rfl

theorem normalRightLast (A : SignedPoints) :
    Snake.Last (fun i => -A.normalSign i) (Snake.rebracket (normalRightInsert A)) := by
  rw [normalRightInsert_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨rfl, ?_⟩
    simp [Snake.rebracket, IntervalDiagram.post, IntervalDiagram.transport, IntervalDiagram.pair,
      IntervalGluingData.transport, IntervalGluingData.sum, Signed.pair, Signed.inv, Signed.unitR,
      Signed.ident, Signed.reassoc, Signed.withPositiveSigns, IntervalDiagram.ident, Equiv.sumSumSumComm]
  · intro i
    refine ⟨rfl, ?_⟩
    simp [Snake.rebracket, Snake.secondInclusion, IntervalDiagram.post, IntervalDiagram.transport,
      IntervalDiagram.pair,
      IntervalGluingData.transport, IntervalGluingData.sum, Signed.pair, Signed.inv, Signed.unitR,
      Signed.ident, Signed.reassoc, Signed.withPositiveSigns, IntervalDiagram.ident, Equiv.sumSumSumComm,
      IntervalDiagram.ketBordism, IntervalDiagram.reindex, IntervalDiagram.ketPermutation]
  · exact one_mul _

theorem normalRightFirst (A : SignedPoints) :
    Snake.First (fun i => -A.normalSign i)
      (Snake.rebracket (IntervalDiagram.post (normalOps.exchangeOuterRight A A.bar) (normalRightInsert A))) := by
  rw [normalRightReverse_eq, normalRightInsert_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact ⟨rfl, rfl⟩
  · intro i
    refine ⟨rfl, ?_⟩
    change (1 : ℤˣ) * ((-1) * (1 * (1 * (A.normalSign i * 1 * 1)))) = -A.normalSign i
    simp
  · exact one_mul _

theorem normalLeftContraction (A : SignedPoints) :
    IntervalDiagram.comp (IntervalDiagram.dag (normalLeftInsert A))
      (IntervalDiagram.post (normalOps.exchangeOuterLeft A A.bar) (normalLeftInsert A)) =
        IntervalDiagram.ident A.pt :=
  Snake.contract (normalLeftFirst A) (normalLeftLast A)

theorem normalRightContraction (A : SignedPoints) :
    IntervalDiagram.comp (IntervalDiagram.dag (normalRightInsert A))
      (IntervalDiagram.post (normalOps.exchangeOuterRight A A.bar) (normalRightInsert A)) =
        IntervalDiagram.ident A.pt :=
  Snake.contract_right (normalRightLast A) (normalRightFirst A)

theorem normalAtCylinder (A : SignedPoints) (t : ℝ) :
    (collars.collars normalThermal).cyl A t = IntervalDiagram.ident A.pt := normalCyl_eq A t

/-- Both cylinder tests use the normal-direction frame and the unchanged
signed reversal maps. We use A = Ā̄ for double conjugation. -/
theorem normalContractions :
    Bordisms.CylinderContractions (bordisms := source) (cylinders := collars) (ht := normalThermal)
      (conjugation := conjugation) normalGeometry := by
  constructor
  · intro A s t _ _
    dsimp only [BoundaryOps.CollarContraction.contract, BoundaryOps.BoundaryGeometry.leftContraction]
    simp only [normalAtCylinder]
    exact normalLeftContraction A
  · intro L A s t _ _
    dsimp only [BoundaryOps.CollarContraction.contract, BoundaryOps.BoundaryGeometry.rightContraction]
    simp only [normalAtCylinder]
    exact normalRightContraction A

end Wormholes.PinPair.IntervalModel.NormalConjugation
