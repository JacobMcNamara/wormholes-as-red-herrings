module

public import Wormholes.BUAuxiliaryConjugation
public import Wormholes.BUSums
public import Wormholes.LpAntiunitary

/-!
# Conjugation on direct sums of spatial manifolds

For X = ⨁ᵢ Bᵢ set X̄ = ⨁ᵢ B̄ᵢ. Conjugation on ⟨⟨A | X⟩⟩ acts on each
summand separately. For ⟨⟨Ā | X⟩⟩ use the specified identification
of Ā̄ with A after conjugating.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

/-- Conjugate each spatial manifold in the formal direct sum. -/
abbrev barSum (kets : KetBordisms spatial disjointUnion cylinders) (X : BUSum.{w} bordisms partitionFunction
    traceFolds) : BUSum.{w} bordisms partitionFunction traceFolds where
  Index := X.Index
  summand i := kets.bar (X.summand i)

variable (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
  (X : BUSum.{w} bordisms partitionFunction traceFolds) (A : Obj)

/-- The antiunitary ⟨⟨Ā | X⟩⟩ → ⟨⟨A | X̄⟩⟩. -/
def sumAuxiliary : X.overlapSpace (kets.bar A) ≃ₗᵢ⋆[ℂ] (barSum kets X).overlapSpace A :=
  lpAntiunitary (fun i : X.Index => auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds
    A (X.summand i))

@[simp] theorem sumAuxiliary_apply (x : X.overlapSpace (kets.bar A)) (i : X.Index) :
    sumAuxiliary symmetricLaws unitorLaws X A x i = auxiliaryConjugation symmetricLaws unitorLaws
      partitionFunction traceFolds A (X.summand i) (x i) := rfl

@[simp] theorem sumAuxiliary_symm_apply (x : (barSum kets X).overlapSpace A) (i : X.Index) :
    (sumAuxiliary symmetricLaws unitorLaws X A).symm x i =
      (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds A (X.summand i)).symm
        (x i) := rfl

@[simp] theorem sumAuxiliary_single (i : X.Index) (x : bordisms.HSHom partitionFunction (kets.bar A) (X.summand i)) :
    sumAuxiliary symmetricLaws unitorLaws X A (lp.single 2 i x) =
      lp.single 2 i (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds A
        (X.summand i) x) :=
  lpAntiunitary_single (fun j : X.Index => auxiliaryConjugation symmetricLaws unitorLaws partitionFunction
    traceFolds A (X.summand j)) i x

@[simp] theorem sumAuxiliary_symm_single (i : X.Index) (x : bordisms.HSHom partitionFunction A (kets.bar (X.summand i))) :
    (sumAuxiliary symmetricLaws unitorLaws X A).symm (lp.single 2 i x) =
      lp.single 2 i ((auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds A
        (X.summand i)).symm x) :=
  lpAntiunitary_symm_single (fun j : X.Index => auxiliaryConjugation symmetricLaws unitorLaws partitionFunction
    traceFolds A (X.summand j)) i x

/-- The antiunitary ⟨⟨A | X⟩⟩ → ⟨⟨Ā | X̄⟩⟩. -/
def sumOverlap : X.overlapSpace A ≃ₗᵢ⋆[ℂ] (barSum kets X).overlapSpace (kets.bar A) :=
  lpAntiunitary (fun i : X.Index => hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A
    (X.summand i))

@[simp] theorem sumOverlap_apply (x : X.overlapSpace A) (i : X.Index) :
    sumOverlap symmetricLaws unitorLaws X A x i = hsConjugation symmetricLaws unitorLaws partitionFunction
      traceFolds A (X.summand i) (x i) := rfl

@[simp] theorem sumOverlap_symm_apply (x : (barSum kets X).overlapSpace (kets.bar A)) (i : X.Index) :
    (sumOverlap symmetricLaws unitorLaws X A).symm x i =
      (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A (X.summand i)).symm (x i) := rfl

@[simp] theorem sumOverlap_single (i : X.Index) (x : bordisms.HSHom partitionFunction A (X.summand i)) :
    sumOverlap symmetricLaws unitorLaws X A (lp.single 2 i x) =
      lp.single 2 i (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A (X.summand i) x) :=
  lpAntiunitary_single (fun j : X.Index => hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds
    A (X.summand j)) i x

@[simp] theorem sumOverlap_symm_single (i : X.Index)
    (x : bordisms.HSHom partitionFunction (kets.bar A) (kets.bar (X.summand i))) :
    (sumOverlap symmetricLaws unitorLaws X A).symm (lp.single 2 i x) =
      lp.single 2 i ((hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A
        (X.summand i)).symm x) :=
  lpAntiunitary_symm_single (fun j : X.Index => hsConjugation symmetricLaws unitorLaws partitionFunction
    traceFolds A (X.summand j)) i x

end Wormholes.TracePairingData.CBU
