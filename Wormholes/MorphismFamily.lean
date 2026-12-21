module

public import Wormholes.MorphismDiagrams

/-!
# Diagram families of traced actions

Each index carries its own group, matrix action and traced action on a
represented object. The diagonal spaces are the complex spans of the paired
group elements. Distinct indices have zero space, even when the underlying
projection objects coincide.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

namespace ProjectorImage.TracedAction

variable {X : ProjectorImage bordisms partitionFunction traceFolds} {G I : Type*} [Group G] [Fintype I]
  {M : MatrixAction G I} (a : X.TracedAction M)

theorem span_pairs_id : ((1, 𝟙 X) : MatrixMorphismPair X X I I) ∈ Submodule.span ℂ a.pairs :=
  Submodule.subset_span ⟨1, Prod.ext M.one a.one⟩

theorem span_pairs_dagger (p : MatrixMorphismPair X X I I) (hp : p ∈ Submodule.span ℂ a.pairs) :
    (p.1ᴴ, imageDagger partitionFunction traceFolds p.2) ∈ Submodule.span ℂ a.pairs := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨g, rfl⟩ := hp
    exact Submodule.subset_span ⟨g⁻¹, Prod.ext (M.dagger g).symm (a.dagger g).symm⟩
  | zero => simp [Prod.mk_zero_zero]
  | add p q _ _ ih jh =>
    simpa only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, conjTranspose_add,
      imageDagger_add] using
      (Submodule.span ℂ a.pairs).add_mem ih jh
  | smul c p _ ih =>
    simpa only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, conjTranspose_smul,
      imageDagger_smul] using
      (Submodule.span ℂ a.pairs).smul_mem (star c) ih

theorem span_pairs_comp (p q : MatrixMorphismPair X X I I)
    (hp : p ∈ Submodule.span ℂ a.pairs) (hq : q ∈ Submodule.span ℂ a.pairs) :
    (p.1 * q.1, q.2 ≫ p.2) ∈ Submodule.span ℂ a.pairs := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨g, rfl⟩ := hp
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨k, rfl⟩ := hq
      exact Submodule.subset_span ⟨g * k, Prod.ext (M.mul g k) (a.mul g k)⟩
    | zero => simp [Prod.mk_zero_zero]
    | add p q _ _ ih jh =>
      simpa only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Matrix.mul_add,
        Preadditive.add_comp] using
        (Submodule.span ℂ a.pairs).add_mem ih jh
    | smul c p _ ih =>
      simpa only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, Matrix.mul_smul,
        Linear.smul_comp] using
        (Submodule.span ℂ a.pairs).smul_mem c ih
  | zero => simp [Prod.mk_zero_zero]
  | add p q _ _ ih jh =>
    simpa only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Matrix.add_mul,
      Preadditive.comp_add] using
      (Submodule.span ℂ a.pairs).add_mem ih jh
  | smul c p _ ih =>
    simpa only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, Matrix.smul_mul,
      Linear.comp_smul] using
      (Submodule.span ℂ a.pairs).smul_mem c ih

end ProjectorImage.TracedAction

namespace MorphismDiagrams

variable {ι : Type*} (cylinders : bordisms.CylinderSemigroup) (X : ι →
  ProjectorImage bordisms partitionFunction traceFolds)
  (E : ι → Type*) [∀ i, Fintype (E i)] {B : ι → Type*} [∀ i, Group (B i)]
  (M : ∀ i, MatrixAction (B i) (E i)) (a : ∀ i, (X i).TracedAction (M i))

def familyHom (i j : ι) : Submodule ℂ (MatrixMorphismPair (X j) (X i) (E j) (E i)) :=
  if h : i = j then by subst j; exact Submodule.span ℂ (a i).pairs else ⊥

private theorem familyHom_diag (i : ι) :
    familyHom X E M a i i = Submodule.span ℂ (a i).pairs := by
  simp [familyHom]

private theorem familyHom_offDiag (i j : ι) (h : i ≠ j) : familyHom X E M a i j = ⊥ := by
  simp [familyHom, h]

/-- The diagram system having the individual traced actions as its diagonal blocks. -/
def family : MorphismDiagrams X E (fun i => (a i).hsProjector) where
  hom := familyHom X E M a
  identity i := by
    rw [familyHom_diag]
    exact (a i).span_pairs_id
  dagger := by
    intro i j p hp
    by_cases hij : i = j
    · subst j
      rw [familyHom_diag] at hp ⊢
      exact (a i).span_pairs_dagger p hp
    · rw [familyHom_offDiag X E M a i j hij, Submodule.mem_bot] at hp
      subst p
      simp [Prod.mk_zero_zero]
  comp := by
    intro i j k p q hp hq
    by_cases hij : i = j
    · subst j
      by_cases hik : i = k
      · subst k
        rw [familyHom_diag] at hp hq ⊢
        exact (a i).span_pairs_comp p q hp hq
      · rw [familyHom_offDiag X E M a i k hik, Submodule.mem_bot] at hq
        subst q
        simp [Prod.mk_zero_zero]
    · rw [familyHom_offDiag X E M a i j hij, Submodule.mem_bot] at hp
      subst p
      simp [Prod.mk_zero_zero]
  gram := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [familyHom_diag]
      exact ((a i).gramMatch cylinders).span
    · rw [familyHom_offDiag X E M a i j hij]
      intro p hp q hq
      have hp0 : p = 0 := by simpa using hp
      have hq0 : q = 0 := by simpa using hq
      subst p q
      simp

theorem family_diag (i : ι) :
    (family cylinders X E M a).hom i i = Submodule.span ℂ (a i).pairs :=
  familyHom_diag X E M a i

theorem family_offDiag (i j : ι) (h : i ≠ j) :
    (family cylinders X E M a).hom i j = ⊥ :=
  familyHom_offDiag X E M a i j h

end MorphismDiagrams
end Wormholes.TracePairingData
