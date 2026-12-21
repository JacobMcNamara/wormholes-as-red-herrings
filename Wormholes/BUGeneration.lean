module

public import Wormholes.BUEmbedding

/-!
# Direct sums of objects of 𝒞_BU^vN

For X = ⨁ᵢ Bᵢ the range projections of the summand inclusions sum
strongly to the identity on each ⟨⟨A | X⟩⟩. Composing with a summand
inclusion and the adjoint of another gives the corresponding matrix
entry of a morphism.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BUSum

set_option synthInstance.maxHeartbeats 35000
set_option maxHeartbeats 700000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (X : BUSum.{w} bordisms partitionFunction traceFolds)

/-- The original object at a summand of a Hilbert sum. -/
abbrev summandObject (i : X.Index) : CBUvN bordisms partitionFunction traceFolds := ⟨X.summand i⟩

/-- The inclusion of the ith summand into X. -/
def includeSummand (i : X.Index) : singleton.{w} (X.summandObject i) ⟶ X :=
  mkHom (M := 1) (fun A =>
    (lp.singleContinuousLinearMap ℂ (fun j => bordisms.HSHom partitionFunction A (X.summand j)) 2 i).comp
      (lp.evalCLM ℂ (fun _ : PUnit.{w+1} => bordisms.HSHom partitionFunction A (X.summand i)) 2 PUnit.unit))
    (fun A => by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      change ‖lp.single (E := fun j => bordisms.HSHom partitionFunction A (X.summand j)) 2 i (x PUnit.unit)‖ ≤
        1 * ‖x‖
      rw [lp.norm_single (by norm_num), one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x PUnit.unit) (by
      intro A B U h x
      exact (right_single U h i (x PUnit.unit)).symm)

@[simp] theorem includeSummand_apply (i : X.Index) (A : Obj)
    (x : (singleton.{w} (X.summandObject i)).overlapSpace A) :
    (X.includeSummand i).val A x = lp.single 2 i (x PUnit.unit) := rfl

/-- The adjoint extracts one coordinate as a vector in the one-term sum. -/
@[simp] theorem dagger_includeSummand_apply (i : X.Index) (A : Obj) (x : X.overlapSpace A) :
    (dagger (X.includeSummand i)).val A x = lp.single 2 PUnit.unit (x i) := by
  apply ext_inner_left ℂ
  intro y
  rw [dagger_apply, ContinuousLinearMap.adjoint_inner_right, includeSummand_apply,
    lp.inner_single_left, lp.inner_single_right]

@[simp] theorem includeSummand_dagger (i : X.Index) :
    X.includeSummand i ≫ dagger (X.includeSummand i) = 𝟙 (singleton.{w} (X.summandObject i)) := by
  apply arrow_ext
  intro A x
  rw [comp_apply, dagger_includeSummand_apply, includeSummand_apply, lp.single_apply_self]
  apply lp.ext
  funext j
  cases j
  rw [lp.single_apply_self]
  rfl

theorem includeSummand_dagger_ne {i j : X.Index} (h : i ≠ j) :
    X.includeSummand i ≫ dagger (X.includeSummand j) = 0 := by
  apply arrow_ext
  intro A x
  rw [comp_apply, dagger_includeSummand_apply, includeSummand_apply,
    lp.single_apply_ne _ _ _ h.symm, lp.single_zero]
  rfl

/-- The range projections converge strongly to the identity, with no
restriction on the cardinality of the index type. -/
theorem hasSum_includeSummand_dagger (A : Obj) (x : X.overlapSpace A) :
    HasSum (fun i => (dagger (X.includeSummand i) ≫ X.includeSummand i).val A x) x := by
  simp only [comp_apply, includeSummand_apply, dagger_includeSummand_apply, lp.single_apply_self]
  exact lp.hasSum_single ENNReal.ofNat_ne_top x

variable {X} {Y : BUSum.{w} bordisms partitionFunction traceFolds}

/-- Each operator matrix entry is obtained by categorical compression. -/
theorem includeSummand_comp_dagger (f : X ⟶ Y) (i : X.Index) (j : Y.Index) :
    X.includeSummand i ≫ f ≫ dagger (Y.includeSummand j) =
      amplify.{w} (X := X.summandObject i) (Y := Y.summandObject j) (entry f i j) := by
  apply arrow_ext
  intro A x
  apply lp.ext
  funext k
  cases k
  rw [comp_apply, comp_apply, dagger_includeSummand_apply, lp.single_apply_self]
  rfl

/-- The restrictions to the summands determine a morphism out of a sum. -/
theorem includeSummand_ext {f g : X ⟶ Y} (h : ∀ i, X.includeSummand i ≫ f = X.includeSummand i ≫ g) :
    f = g := by
  apply entry_ext
  intro i j
  have e := congrArg (fun k : singleton.{w} (X.summandObject i) ⟶ Y =>
    k ≫ dagger (Y.includeSummand j)) (h i)
  simp only [Category.assoc, includeSummand_comp_dagger] at e
  simpa only [compress_amplify] using congrArg compress e

end Wormholes.TracePairingData.BUSum
