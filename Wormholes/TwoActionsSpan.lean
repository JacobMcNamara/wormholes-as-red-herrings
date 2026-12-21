module

public import Wormholes.TwoActions

/-!
# Spans and transfer uniqueness for two linked actions

The base action and linking maps span their respective diagram spaces.
Consequently traces against adjoints of the linking maps determine transfer
on their span.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes.TwoActions

variable {G H K : Type*} [Group G] [Group H]
  {E C : Bool → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (C i)]
  {L : G → Matrix (E false) (E false) ℂ}
  {R : G → Matrix (C false) (C false) ℂ}
  {P : H → Matrix (E true) (E true) ℂ}
  {Q : H → Matrix (C true) (C true) ℂ}
  {M : K → Matrix (E false) (E true) ℂ}
  {N : K → Matrix (C false) (C true) ℂ}
  (A : TwoActions L R P Q M N)

/-- The linking maps span the corresponding diagram space. -/
theorem maps_span :
    A.diagrams.hom false true = Submodule.span ℂ (Set.range fun k => (M k, N k)) := by
  apply le_antisymm
  · change Submodule.span ℂ (MatrixDiagrams.through (maps L R P Q M N) false true) ≤ _
    apply Submodule.span_le.mpr
    rintro p ⟨j, a, ha, b, hb, rfl⟩
    change Down L R P Q M N _ _ _ at ha hb
    cases ha with
    | base g =>
      cases hb with
      | map k =>
        obtain ⟨k', hk, hk'⟩ := A.left g⁻¹ k
        apply Submodule.subset_span
        exact ⟨k', by simp only [MatrixPair.mul, MatrixPair.adj,
          A.base.star_left, A.base.star_right, hk, hk']⟩
  · apply Submodule.span_le.mpr
    rintro p ⟨k, rfl⟩
    exact A.map_mem k

/-- The base action spans the base endomorphism diagram space. -/
theorem base_span :
    A.diagrams.hom false false = Submodule.span ℂ (Set.range fun g => (L g, R g)) := by
  apply le_antisymm
  · change Submodule.span ℂ (MatrixDiagrams.through (maps L R P Q M N) false false) ≤ _
    apply Submodule.span_le.mpr
    rintro p ⟨j, a, ha, b, hb, rfl⟩
    change Down L R P Q M N _ _ _ at ha hb
    cases ha with
    | base g =>
      cases hb with
      | base h =>
        apply Submodule.subset_span
        exact ⟨g⁻¹ * h, by simp only [MatrixPair.mul, MatrixPair.adj,
          A.base.star_left, A.base.star_right, A.base.mul_left, A.base.mul_right]⟩
  · apply Submodule.span_le.mpr
    rintro p ⟨g, rfl⟩
    exact A.base_mem g

/-- Every matrix in the linking-map span has a paired diagram representative. -/
theorem exists_pair (y : Matrix (E false) (E true) ℂ)
    (hy : y ∈ Submodule.span ℂ (Set.range M)) :
    ∃ z : Matrix (C false) (C true) ℂ, (y, z) ∈ A.diagrams.hom false true := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    exact ⟨N k, A.map_mem k⟩
  | zero => exact ⟨0, (A.diagrams.hom false true).zero_mem⟩
  | add a b _ _ ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, (A.diagrams.hom false true).add_mem hu hv⟩
  | smul c a _ ha =>
    obtain ⟨u, hu⟩ := ha
    exact ⟨c • u, (A.diagrams.hom false true).smul_mem c hu⟩

/-- Trace tests against adjoints of the linking maps characterize transfer. -/
theorem transfer_unique (x : Matrix (C false) (C true) ℂ)
    (y : Matrix (E false) (E true) ℂ)
    (hy : y ∈ Submodule.span ℂ (Set.range M))
    (hp : ∀ k, ((M k)ᴴ * y).trace = ((N k)ᴴ * x).trace) :
    A.diagrams.transfer false true x = y := by
  obtain ⟨z, hz⟩ := A.exists_pair y hy
  have htest (d : MatrixPair E C false true)
      (hd : d ∈ Submodule.span ℂ (Set.range fun k => (M k, N k))) :
      ((A.diagrams.project false true x).val.1 * d.1ᴴ).trace =
        (y * d.1ᴴ).trace := by
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨k, rfl⟩ := hd
      rw [A.diagrams.project_trace false true x _ (A.diagrams.dagger _ (A.map_mem k))]
      exact (Matrix.trace_mul_comm x (N k)ᴴ).trans
        ((hp k).symm.trans (Matrix.trace_mul_comm (M k)ᴴ y))
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [Prod.fst_add, Matrix.conjTranspose_add, Matrix.mul_add,
        Matrix.trace_add, ha, hb]
    | smul c a _ ha =>
      simp only [Prod.smul_fst, Matrix.conjTranspose_smul, Matrix.mul_smul,
        Matrix.trace_smul, ha]
  have he : (A.diagrams.project false true x).val = (y, z) := by
    apply A.diagrams.ext_trace _ _ (A.diagrams.project false true x).property hz
    intro d hd
    have hdag := A.diagrams.dagger d hd
    rw [A.maps_span] at hdag
    simpa only [Matrix.conjTranspose_conjTranspose] using htest _ hdag
  exact congrArg Prod.fst he

end Wormholes.TwoActions
