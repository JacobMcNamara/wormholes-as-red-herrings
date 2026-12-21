module

public import Wormholes.BUEntries

/-!
# Morphisms between direct sums of spatial manifolds

Given a uniformly bounded family of operators ⟨⟨A | X⟩⟩ → ⟨⟨A | Y⟩⟩
indexed by A, it suffices to check that each matrix entry between
summands is a morphism in 𝒞_BU^vN.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BUSum

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : BUSum.{w} bordisms partitionFunction traceFolds} (T : ∀ A, X.overlapSpace A →L[ℂ] Y.overlapSpace A)

/-- Compress a family of operators before imposing the uniform bound. -/
def operatorEntry (i : X.Index) (j : Y.Index) : bordisms.LeftFamily partitionFunction (X.summand i)
    (Y.summand j) :=
  fun A => (lp.evalCLM ℂ (fun k => bordisms.HSHom partitionFunction A (Y.summand k)) 2 j).comp
    ((T A).comp (lp.singleContinuousLinearMap ℂ (fun k => bordisms.HSHom partitionFunction A (X.summand k)) 2 i))

@[simp] theorem operatorEntry_apply (i : X.Index) (j : Y.Index)
    (A : Obj) (x : bordisms.HSHom partitionFunction A (X.summand i)) :
    operatorEntry T i j A x = T A (lp.single 2 i x) j := rfl

variable {M : ℝ} (h : ∀ A, ‖T A‖ ≤ M) (he : ∀ i j, InBicommutant partitionFunction traceFolds
  (operatorEntry T i j))

/-- The common bound controls the entire family. The double-commutant
condition on the entries verifies the intertwining equations. -/
def mkOperator : X ⟶ Y :=
  let f : Family X Y := show lp (fun A => X.overlapSpace A →L[ℂ] Y.overlapSpace A) (⊤ : ENNReal) from
    ⟨T, memℓp_infty ⟨M, by rintro _ ⟨A, rfl⟩; exact h A⟩⟩
  ⟨f, (mem_arrows_iff f).mpr he⟩

@[simp] theorem mkOperator_val (A : Obj) : (mkOperator T h he).val A = T A := rfl

end Wormholes.TracePairingData.BUSum
