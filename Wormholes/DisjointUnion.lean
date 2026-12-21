module

public import Wormholes.PositiveKernel
public import Wormholes.MinimalRealization

/-!
# Isometric inclusion for factorizing disjoint preparations

Factorization of the overlap kernel gives an isometric inclusion from the
completed Hilbert tensor product of the two universal state spaces into the
universal state space for their disjoint boundary. The construction does not
assume or assert surjectivity: the target may also contain states prepared by
connected bordisms. The geometric disjoint-union map and its overlap
factorization are explicit inputs, rather than conclusions about bordisms.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace Wormholes

variable {I J D : Type*}

/-- The completed Hilbert tensor product of two universal state spaces. -/
abbrev TensorHilbert (K : PositiveKernel I) (L : PositiveKernel J) :=
  UniformSpace.Completion (K.Hilbert ⊗[ℂ] L.Hilbert)

/-- A pair of preparation vectors in the completed tensor product. -/
def tensorKet (K : PositiveKernel I) (L : PositiveKernel J) (p : I × J) :
    TensorHilbert K L :=
  ((K.ket p.1 ⊗ₜ[ℂ] L.ket p.2 : K.Hilbert ⊗[ℂ] L.Hilbert) : TensorHilbert K L)

/-- Tensor products of the two preparation families have dense linear span,
without any finiteness assumption on the families or state spaces. -/
theorem closure_span_tensorKet (K : PositiveKernel I) (L : PositiveKernel J) :
    (Submodule.span ℂ (Set.range (tensorKet K L))).topologicalClosure = ⊤ := by
  let S := (Submodule.span ℂ (Set.range (tensorKet K L))).topologicalClosure
  have hclosed : IsClosed (S : Set (TensorHilbert K L)) :=
    Submodule.isClosed_topologicalClosure _
  have hket (i : I) (j : J) : tensorKet K L (i, j) ∈ S :=
    (Submodule.span ℂ (Set.range (tensorKet K L))).le_topologicalClosure
      (Submodule.subset_span ⟨(i, j), rfl⟩)
  have hleft (x : K.Hilbert) (j : J) :
      ((x ⊗ₜ[ℂ] L.ket j : K.Hilbert ⊗[ℂ] L.Hilbert) : TensorHilbert K L) ∈ S := by
    let f : K.Hilbert →L[ℂ] TensorHilbert K L :=
      UniformSpace.Completion.toComplL.comp
        ((TensorProduct.mkL ℂ K.Hilbert L.Hilbert).flip (L.ket j))
    have hspan : Submodule.span ℂ (Set.range K.ket) ≤ S.comap f.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hket i j
    have htop : (⊤ : Submodule ℂ K.Hilbert) ≤ S.comap f.toLinearMap := by
      simpa only [K.closure_span_ket] using
        (Submodule.span ℂ (Set.range K.ket)).topologicalClosure_minimal
          hspan (hclosed.preimage f.continuous)
    exact htop (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ K.Hilbert))
  have hpure (x : K.Hilbert) (y : L.Hilbert) :
      ((x ⊗ₜ[ℂ] y : K.Hilbert ⊗[ℂ] L.Hilbert) : TensorHilbert K L) ∈ S := by
    let f : L.Hilbert →L[ℂ] TensorHilbert K L :=
      UniformSpace.Completion.toComplL.comp (TensorProduct.mkL ℂ K.Hilbert L.Hilbert x)
    have hspan : Submodule.span ℂ (Set.range L.ket) ≤ S.comap f.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact hleft x j
    have htop : (⊤ : Submodule ℂ L.Hilbert) ≤ S.comap f.toLinearMap := by
      simpa only [L.closure_span_ket] using
        (Submodule.span ℂ (Set.range L.ket)).topologicalClosure_minimal
          hspan (hclosed.preimage f.continuous)
    exact htop (Submodule.mem_top : y ∈ (⊤ : Submodule ℂ L.Hilbert))
  apply top_unique
  intro z hz
  clear hz
  change z ∈ S
  induction z using UniformSpace.Completion.induction_on with
  | hp => exact hclosed
  | ih z =>
    induction z using TensorProduct.inductionOn with
    | tmul x y => exact hpure x y
    | add x y hx hy =>
      simpa only [UniformSpace.Completion.coe_add] using S.add_mem hx hy

/-- Overlaps of tensor preparations are products of the two component overlaps. -/
theorem inner_tensorKet (K : PositiveKernel I) (L : PositiveKernel J)
    (p q : I × J) :
    inner ℂ (tensorKet K L p) (tensorKet K L q) =
      K.value p.1 q.1 * L.value p.2 q.2 := by
  simp [tensorKet, TensorProduct.inner_tmul, K.inner_ket, L.inner_ket]

/-- The disjoint-union inclusion from the completed Hilbert tensor product.
Only multiplicativity of the overlap kernel is needed. Surjectivity is not
assumed and is not part of the conclusion. -/
def disjointUnionIsometry
    (K : PositiveKernel I) (L : PositiveKernel J) (M : PositiveKernel D)
    (disjoint : I → J → D)
    (hfactor : ∀ i j i' j',
      M.value (disjoint i j) (disjoint i' j') = K.value i i' * L.value j j') :
    TensorHilbert K L →ₗᵢ[ℂ] M.Hilbert :=
  kernelRealizationIsometry (tensorKet K L)
    (fun p : I × J => M.ket (disjoint p.1 p.2)) (closure_span_tensorKet K L)
    (fun p q => by rw [inner_tensorKet, M.inner_ket, hfactor])

/-- On pure preparation tensors, the inclusion is precisely disjoint union. -/
@[simp]
theorem disjointUnionIsometry_tensorKet
    (K : PositiveKernel I) (L : PositiveKernel J) (M : PositiveKernel D)
    (disjoint : I → J → D)
    (hfactor : ∀ i j i' j',
      M.value (disjoint i j) (disjoint i' j') = K.value i i' * L.value j j')
    (i : I) (j : J) :
    disjointUnionIsometry K L M disjoint hfactor (tensorKet K L (i, j)) =
      M.ket (disjoint i j) :=
  kernelRealizationIsometry_apply (tensorKet K L)
    (fun p : I × J => M.ket (disjoint p.1 p.2)) (closure_span_tensorKet K L)
    (fun p q => by rw [inner_tensorKet, M.inner_ket, hfactor]) (i, j)

end Wormholes
