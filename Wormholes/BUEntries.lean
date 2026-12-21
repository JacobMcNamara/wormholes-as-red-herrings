module

public import Wormholes.BUSums

/-!
# Bounded operator matrices and the regular double commutant

For an already uniformly bounded family on arbitrary Hilbert sums, membership
in the intertwiner space is equivalent to the double-commutant condition on
every matrix entry.  An entry is uniformly bounded by the entire family.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BUSum

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : BUSum.{w} bordisms partitionFunction traceFolds}

theorem right_single {A B : Obj} (rightFamily : bordisms.RightFamily partitionFunction A B)
    (h : InCommutant partitionFunction traceFolds rightFamily)
    (i : X.Index) (x : bordisms.HSHom partitionFunction B (X.summand i)) :
    X.right rightFamily h (lp.single 2 i x) = lp.single 2 i (rightFamily (X.summand i) x) :=
  lpMap_single (fun j => rightFamily (X.summand j)) _ i x

/-- Extract one matrix entry on every regular Hilbert space. -/
def matrix (f : Family X Y) (i : X.Index) (j : Y.Index) :
    bordisms.LeftFamily partitionFunction (X.summand i) (Y.summand j) :=
  fun A => (lp.evalCLM ℂ (fun k => bordisms.HSHom partitionFunction A (Y.summand k)) 2 j).comp
    ((f A).comp (lp.singleContinuousLinearMap ℂ (fun k => bordisms.HSHom partitionFunction A (X.summand k)) 2 i))

@[simp] theorem matrix_apply (f : Family X Y) (i : X.Index) (j : Y.Index)
    (A : Obj) (x : bordisms.HSHom partitionFunction A (X.summand i)) :
    matrix f i j A x = f A (lp.single 2 i x) j := rfl

theorem matrix_norm_le (f : Family X Y) (i : X.Index) (j : Y.Index) (A : Obj) :
    ‖matrix f i j A‖ ≤ ‖f‖ := by
  have ha : ‖f A‖ ≤ ‖f‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero
    (show lp (fun A => X.overlapSpace A →L[ℂ] Y.overlapSpace A) (⊤ : ENNReal) from f) A
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [matrix_apply]
  refine (lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) _ j).trans ?_
  refine ((f A).le_opNorm _).trans ?_
  rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

/-- The bounded-matrix description includes the converse for infinite sums. -/
theorem mem_arrows_iff (f : Family X Y) :
    f ∈ arrows X Y ↔ ∀ i j, InBicommutant partitionFunction traceFolds (matrix f i j) := by
  constructor
  · intro h i j
    refine ⟨⟨‖f‖, matrix_norm_le f i j⟩, ?_⟩
    intro A B U hU x
    have e := h A B U hU (lp.single 2 i x)
    rw [right_single] at e
    exact congrArg (fun z : Y.overlapSpace A => z j) e
  · intro h A B U hU x
    have e : (f A).comp (X.right U hU) = (Y.right U hU).comp (f B) := by
      apply lp.ext_continuousLinearMap (p := 2) (𝕜 := ℂ) ENNReal.ofNat_ne_top
      intro i
      apply ContinuousLinearMap.ext
      intro y
      apply lp.ext
      funext j
      simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
        right_single, right_apply]
      exact (h i j).2 U hU y
    exact DFunLike.congr_fun e x

/-- Each component of an arrow is an actual arrow of the original category. -/
def entry (f : X ⟶ Y) (i : X.Index) (j : Y.Index) :
    vNHom partitionFunction traceFolds (X.summand i) (Y.summand j) :=
  ⟨matrix f.val i j, (mem_arrows_iff f.val).mp f.property i j⟩

@[simp] theorem entry_apply (f : X ⟶ Y) (i : X.Index) (j : Y.Index) (A : Obj)
    (x : bordisms.HSHom partitionFunction A (X.summand i)) :
    (entry f i j).val A x = f.val A (lp.single 2 i x) j := rfl

theorem entry_ext {f g : X ⟶ Y} (h : ∀ i j, entry f i j = entry g i j) : f = g := by
  apply arrow_ext
  intro A x
  have e : f.val A = g.val A := by
    apply lp.ext_continuousLinearMap (p := 2) (𝕜 := ℂ) ENNReal.ofNat_ne_top
    intro i
    apply ContinuousLinearMap.ext
    intro y
    apply lp.ext
    funext j
    exact congrArg (fun t : vNHom partitionFunction traceFolds (X.summand i) (Y.summand j) => t.val A y) (h i j)
  exact DFunLike.congr_fun e x

end Wormholes.TracePairingData.BUSum
