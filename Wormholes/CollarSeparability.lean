module

public import Wormholes.BUTensorUnitImage
public import Wormholes.CompactFromKet
public import Wormholes.BordismCollars

/-!
# Compact evolution and separability of the universal Hilbert spaces

The adjoint of composition through ∅ sends a bordism ket to a vector
in the tensor product of the two universal Hilbert spaces. This gives
compact cylinder operators before reconstruction. A sequence of
positive cylinder parameters tending to zero suffices for separability.
-/

@[expose] public noncomputable section

namespace Wormholes

open TopologicalSpace

/-- A compact operator has separable range even on a nonseparable space. -/
theorem isSeparable_range_of_compact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {T : E →L[ℂ] F} (h : IsCompactOperator T) :
    IsSeparable (Set.range T) := by
  have hs : IsSeparable (⋃ n : ℕ, closure (T '' Metric.closedBall 0 (n : ℝ))) :=
    IsSeparable.iUnion fun n => (h.isCompact_closure_image_closedBall n).isSeparable
  apply hs.mono
  rintro _ ⟨x,rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  exact Set.mem_iUnion.mpr ⟨n, subset_closure ⟨x, by simpa using hn, rfl⟩⟩

namespace TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms₁ : TracePairingData reflection} (spatial :
    bordisms₁.SpatialData)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms₁.TraceFolds) {A B : Obj}

/-- The adjoint of the through-empty inclusion represents each matrix
coefficient of the operator on preparations. -/
theorem throughEmpty_coefficient (k : bordisms₁.HSHom partitionFunction A B)
    (x : bordisms₁.HSHom partitionFunction spatial.empty A)
    (y : bordisms₁.HSHom partitionFunction spatial.empty B) :
    inner ℂ y (compose partitionFunction traceFolds spatial.empty A B k x) =
      inner ℂ (HilbertTensor.pure y (bordisms₁.dagger partitionFunction x))
        ((CBU.throughEmpty spatial partitionFunction traceFolds A B).toContinuousLinearMap.adjoint k) := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  change _ = inner ℂ (CBU.throughEmpty spatial partitionFunction traceFolds A B (HilbertTensor.pure y
    (bordisms₁.dagger partitionFunction x))) k
  rw [CBU.throughEmpty_pure]
  have h := ((compose partitionFunction traceFolds A spatial.empty B).flip (bordisms₁.dagger partitionFunction
    x)).adjoint_inner_right y k
  rw [flip_compose_adjoint, bordisms₁.dagger_invol] at h
  exact h

/-- Restriction to the μ = ∅ summand gives a compact operator, even
when the image of the tensor product is a proper subspace. -/
theorem compact_preparation_action (k : bordisms₁.HSHom partitionFunction A B) :
    IsCompactOperator (compose partitionFunction traceFolds spatial.empty A B k) := by
  let ι := (CBU.throughEmpty spatial partitionFunction traceFolds A B).toContinuousLinearMap
  exact isCompactOperator_of_tensorKet (fun x y => HilbertTensor.pure x y)
    (fun x y z w => HilbertTensor.pure_inner x z y w)
    (HilbertTensor.pure_dense (E := bordisms₁.HSHom partitionFunction spatial.empty B)
      (F := bordisms₁.HSHom partitionFunction A spatial.empty))
    (bordisms₁.dagger partitionFunction) (compose partitionFunction traceFolds spatial.empty A B k) (ι.adjoint k)
    (throughEmpty_coefficient spatial partitionFunction traceFolds k)

include traceFolds in
/-- A countable family of final arrows containing every filling in its
joint image suffices for separability, independently of the labels. -/
theorem separable_of_cut (A : Obj) (C : ℕ → bordisms₁.Hom A A)
    (cut : ∀ f : bordisms₁.Hom spatial.empty A, ∃ n g, bordisms₁.comp (C n) g = f) :
    SeparableSpace (partitionFunction.kernel A).Hilbert := by
  let T (n : ℕ) := compose partitionFunction traceFolds spatial.empty A A (bordisms₁.ket partitionFunction (C n))
  have hs : IsSeparable (⋃ n, Set.range (T n)) :=
    IsSeparable.iUnion fun _ => isSeparable_range_of_compact
      (compact_preparation_action spatial partitionFunction traceFolds _)
  have hk : IsSeparable (Set.range (bordisms₁.homKernel partitionFunction spatial.empty A).ket) := by
    apply hs.mono
    rintro _ ⟨f,rfl⟩
    obtain ⟨n,g,rfl⟩ := cut f
    exact Set.mem_iUnion.mpr ⟨n,bordisms₁.ket partitionFunction g,compose_ket partitionFunction traceFolds _ _⟩
  let := (bordisms₁.homKernel partitionFunction spatial.empty A).dense_span_ket.isSeparable_iff.mp hk.span
  have he := isSeparable_range (spatial.preparationUnitary partitionFunction A).continuous
  rw [(spatial.preparationUnitary partitionFunction A).surjective.range_eq] at he
  exact isSeparable_univ_iff.mp he

end TracePairingData

namespace Bordisms.Cylinders

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed]
  {bordisms₂ : Bordisms Closed Obj} (cylinders : bordisms₂.Cylinders)

include cylinders in
/-- A sequence of increasingly short cylinders covers every filling. -/
theorem separable_of_collars [TopologicalSpace Closed] (partitionFunction :
    PartitionFunction bordisms₂.reflection)
    (traceFolds : bordisms₂.tracePairingData.TraceFolds) (A : Obj) : SeparableSpace (partitionFunction.kernel
      A).Hilbert := by
  apply TracePairingData.separable_of_cut bordisms₂.spatial partitionFunction traceFolds A
    (fun n => cylinders.atTime A (1 / (n+1 : ℝ)) (by positivity))
  intro f
  obtain ⟨s, hs, g, hg⟩ := cylinders.cut f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hs
  refine ⟨n, bordisms₂.comp (cylinders.atTime A _ (sub_pos.mpr hn)) g, ?_⟩
  change bordisms₂.comp (cylinders.atTime A _ _) (bordisms₂.comp (cylinders.atTime A _ _) g) = f
  rw [← bordisms₂.assoc, ← cylinders.append]
  simpa only [add_sub_cancel] using hg

end Bordisms.Cylinders

end Wormholes
