module

public import Wormholes.SimpleTransfer

/-!
# Generator spans and uniqueness for a simple target

The diagram space ending at the common target is exactly the span of the
given maps. Its reverse span is therefore separated by traces against
these maps, which characterizes transfer on the reverse space.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes.SimpleTarget

variable {I : Type*} {E C : Option I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)]
  {J K : I → Type*} [∀ i, Group (J i)]
  {L : ∀ i, J i → Matrix (E (some i)) (E (some i)) ℂ}
  {R : ∀ i, J i → Matrix (C (some i)) (C (some i)) ℂ}
  {M : ∀ i, K i → Matrix (E none) (E (some i)) ℂ}
  {N : ∀ i, K i → Matrix (C none) (C (some i)) ℂ}
  (H : SimpleTarget L R M N)

/-- Maps to the common target span the corresponding diagram space. -/
theorem maps_span (i : I) :
    H.diagrams.hom none (some i) = Submodule.span ℂ (Set.range fun k => (M i k, N i k)) := by
  apply le_antisymm
  · change Submodule.span ℂ (MatrixDiagrams.through (maps L R M N) none (some i)) ≤ _
    apply Submodule.span_le.mpr
    rintro p ⟨j, a, ha, b, hb, rfl⟩
    change Down L R M N _ _ _ at ha hb
    cases ha with
    | base =>
      cases hb with
      | map i k =>
        apply Submodule.subset_span
        exact ⟨k, by simp [MatrixPair.mul, MatrixPair.adj]⟩
  · apply Submodule.span_le.mpr
    rintro p ⟨k, rfl⟩
    exact H.map_mem i k

/-- Every matrix in the adjoint-generator span has a paired diagram representative. -/
theorem exists_adjoint_pair (i : I) (y : Matrix (E (some i)) (E none) ℂ)
    (hy : y ∈ Submodule.span ℂ (Set.range fun k => (M i k)ᴴ)) :
    ∃ z : Matrix (C (some i)) (C none) ℂ, (y, z) ∈ H.diagrams.hom (some i) none := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    exact ⟨(N i k)ᴴ, H.diagrams.dagger _ (H.map_mem i k)⟩
  | zero => exact ⟨0, (H.diagrams.hom (some i) none).zero_mem⟩
  | add a b _ _ ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, (H.diagrams.hom (some i) none).add_mem hu hv⟩
  | smul c a _ ha =>
    obtain ⟨u, hu⟩ := ha
    exact ⟨c • u, (H.diagrams.hom (some i) none).smul_mem c hu⟩

/-- Trace tests against the original maps characterize the transferred matrix. -/
theorem transfer_unique (i : I) (x : Matrix (C (some i)) (C none) ℂ)
    (y : Matrix (E (some i)) (E none) ℂ)
    (hy : y ∈ Submodule.span ℂ (Set.range fun k => (M i k)ᴴ))
    (hp : ∀ k, (M i k * y).trace = (N i k * x).trace) :
    H.diagrams.transfer (some i) none x = y := by
  obtain ⟨z, hz⟩ := H.exists_adjoint_pair i y hy
  have he : (H.diagrams.project (some i) none x).val = (y, z) := by
    apply H.diagrams.ext_trace _ _ (H.diagrams.project (some i) none x).property hz
    intro d hd
    rw [H.maps_span i] at hd
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨k, rfl⟩ := hd
      rw [H.diagrams.project_trace (some i) none x _ (H.map_mem i k)]
      exact (Matrix.trace_mul_comm x (N i k)).trans
        ((hp k).symm.trans (Matrix.trace_mul_comm (M i k) y))
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [Prod.fst_add, Matrix.mul_add, Matrix.trace_add, ha, hb]
    | smul c a _ ha =>
      simp only [Prod.smul_fst, Matrix.mul_smul, Matrix.trace_smul, ha]
  exact congrArg Prod.fst he

end Wormholes.SimpleTarget
