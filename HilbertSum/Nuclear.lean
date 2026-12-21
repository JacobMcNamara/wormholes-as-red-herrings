module

public import TauCeti.Analysis.Normed.Operator.Nuclear
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Normed.Module.ApproximationProperty.SequenceSpace
import TauCeti.Analysis.Normed.Module.ApproximationProperty.TensorProduct
import TauCeti.Analysis.Normed.Module.ApproximationProperty.Transport

/-!
# Nuclear operators from two square-summable families of columns

For bounded operators `S : E → F` and `T : E → G` the composition
`T S†` is nuclear when both operators are Hilbert–Schmidt. Expanding
in any Hilbert basis of E gives a nuclear series. For F = G the same
series computes Tau Ceti's nuclear trace, with no countability hypothesis.
-/

@[expose] public noncomputable section

namespace HilbertSum

open TauCeti

variable {𝕜 E F G ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

section Columns

variable (b : HilbertBasis ι 𝕜 E) (S : E →L[𝕜] F) (T : E →L[𝕜] G)
  (hS : Summable fun i => ‖S (b i)‖ ^ 2) (hT : Summable fun i => ‖T (b i)‖ ^ 2)

omit [CompleteSpace E] [CompleteSpace G] in
include hS hT in
private theorem summable_column_product :
    Summable fun i => ‖InnerProductSpace.toDual 𝕜 F (S (b i))‖ * ‖T (b i)‖ := by
  simp only [LinearIsometryEquiv.norm_map]
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun i => by
      nlinarith [sq_nonneg (‖S (b i)‖ - ‖T (b i)‖), sq_nonneg ‖S (b i)‖,
        sq_nonneg ‖T (b i)‖]) (hS.add hT)

omit [CompleteSpace G] in
private theorem column_expansion (x : F) :
    HasSum (fun i => InnerProductSpace.toDual 𝕜 F (S (b i)) x • T (b i))
      (T.comp S.adjoint x) := by
  refine ((b.hasSum_repr (S.adjoint x)).mapL T).congr_fun fun i => ?_
  rw [map_smul, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

include hS hT in
theorem nuclear_comp_adjoint :
    T.comp S.adjoint ∈ nuclearOperators 𝕜 F G := by
  obtain ⟨u, hu⟩ := CompletedProjectiveTensor.summable_coe_tmul 𝕜
    (summable_column_product b S T hS hT)
  refine mem_nuclearOperators.mpr ⟨u, ContinuousLinearMap.ext fun x => ?_⟩
  exact (CompletedProjectiveTensor.hasSum_toContinuousLinearMap_apply hu x).unique
    (column_expansion b S T x)

end Columns

/-- The approximation property needed to evaluate Tau Ceti's nuclear
trace holds in any Hilbert space by transport to an arbitrary ℓ² space. -/
theorem trace_kernel (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    (CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E).ker ≤
      (CompletedProjectiveTensor.trace 𝕜 E).ker := by
  obtain ⟨I,b,_⟩ := exists_hilbertBasis 𝕜 E
  have hp : HasApproximationProperty 𝕜 E := by
    apply b.repr.toContinuousLinearEquiv.hasApproximationProperty_iff.mpr
    exact (hasMetricApproximationProperty_lp (𝕜 := 𝕜) (ι := I)
      (p := 2) (by norm_num)).hasBoundedApproximationProperty.hasApproximationProperty
  exact fun u hu => hasApproximationProperty_iff_trace_eq_zero_of_toContinuousLinearMap_eq_zero.mp
    hp u hu

/-- The trace of a nuclear operator on a Hilbert space. -/
def nuclearTrace {T : E →L[𝕜] E} (hT : T ∈ nuclearOperators 𝕜 E E) : 𝕜 :=
  NuclearOperator.trace (trace_kernel 𝕜 E) (NuclearOperator.mk' hT)

/-- The trace of `T S†` computed on the common source of the factors. -/
theorem hasSum_trace_comp_adjoint (b : HilbertBasis ι 𝕜 E) (S T : E →L[𝕜] F)
    (hS : Summable fun i => ‖S (b i)‖ ^ 2) (hT : Summable fun i => ‖T (b i)‖ ^ 2) :
    HasSum (fun i => inner 𝕜 (S (b i)) (T (b i)))
      (nuclearTrace (nuclear_comp_adjoint b S T hS hT)) :=
  NuclearOperator.hasSum_trace (trace_kernel 𝕜 F) (T := NuclearOperator.mk'
    (nuclear_comp_adjoint b S T hS hT)) (summable_column_product b S T hS hT)
    (by simpa only [NuclearOperator.toContinuousLinearMap_mk'] using column_expansion b S T)

/-- A factorization witnesses membership and computes the trace on the
given operator itself, without changing its type by a dependent rewrite. -/
theorem trace_of_comp_adjoint {A : F →L[𝕜] F}
    (b : HilbertBasis ι 𝕜 E) (S T : E →L[𝕜] F)
    (hS : Summable fun i => ‖S (b i)‖ ^ 2) (hT : Summable fun i => ‖T (b i)‖ ^ 2)
    (h : A = T.comp S.adjoint) :
    ∃ hA : A ∈ nuclearOperators 𝕜 F F,
      HasSum (fun i => inner 𝕜 (S (b i)) (T (b i))) (nuclearTrace hA) := by
  subst A
  exact ⟨_, hasSum_trace_comp_adjoint b S T hS hT⟩

end HilbertSum
