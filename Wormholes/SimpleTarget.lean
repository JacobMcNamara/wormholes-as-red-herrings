module

public import Wormholes.ContractionDiagrams
public import Wormholes.CharacterDiagrams

/-!
# Adding families of maps to a simple object

The indices may carry unrelated groups of symmetries. Each family of
maps to the common simple object is stable under its group and each
product of a map with the adjoint of another has a common scalar value.
This gives a single comparison of diagrams at all indices, with morphisms
between different indices as well as endomorphisms.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes

variable {I : Type*} {E C : Option I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)]
  {J K : I → Type*} [∀ i, Group (J i)]
  (L : ∀ i, J i → Matrix (E (some i)) (E (some i)) ℂ)
  (R : ∀ i, J i → Matrix (C (some i)) (C (some i)) ℂ)
  (M : ∀ i, K i → Matrix (E none) (E (some i)) ℂ)
  (N : ∀ i, K i → Matrix (C none) (C (some i)) ℂ)

structure SimpleTarget : Prop where
  dimension : Fintype.card (E none) = Fintype.card (C none)
  action : ∀ i, CommonCharacter (L i) (R i)
  stable : ∀ i k g, ∃ k', M i k * L i g = M i k' ∧ N i k * R i g = N i k'
  scalar : ∀ i k k', ∃ c : ℂ,
    M i k * (M i k')ᴴ = c • (1 : Matrix (E none) (E none) ℂ) ∧
    N i k * (N i k')ᴴ = c • (1 : Matrix (C none) (C none) ℂ)

namespace SimpleTarget
open MatrixDiagrams

inductive Down : ∀ i j, MatrixPair E C i j → Prop
  | base : Down none none (1,1)
  | act (i) (g : J i) : Down (some i) (some i) (L i g,R i g)
  | map (i) (k : K i) : Down none (some i) (M i k,N i k)

def maps (i j) : Set (MatrixPair E C i j) := {a | Down L R M N i j a}

variable {L R M N} (H : SimpleTarget L R M N)
include H

theorem contractions : MatrixDiagrams.Contractions (maps L R M N) where
  identity := by
    rintro (_ | i)
    · exact Down.base
    · have h := Down.act (L := L) (R := R) (M := M) (N := N) i 1
      rw [(H.action i).one_left, (H.action i).one_right] at h
      exact h
  comp := by
    intro i j k a b ha hb
    change Down L R M N _ _ _ at ha hb ⊢
    cases ha with
    | base =>
      simpa [MatrixPair.mul] using hb
    | act i g =>
      cases hb with
      | act _ h =>
        simpa only [MatrixPair.mul, (H.action i).mul_left, (H.action i).mul_right] using
          Down.act (L := L) (R := R) (M := M) (N := N) i (g * h)
    | map i x =>
      cases hb with
      | act _ g =>
        obtain ⟨z,hz,hz'⟩ := H.stable i x g
        simp only [MatrixPair.mul,hz,hz']
        exact Down.map _ _
  reduce := by
    intro i j k a b ha hb
    change Down L R M N _ _ _ at ha hb
    cases ha with
    | base =>
      cases hb
      apply Submodule.subset_span
      exact ⟨none,_,Down.base,_,Down.base,by simp [MatrixPair.mul,MatrixPair.adj]⟩
    | act i g =>
      cases hb with
      | act _ h =>
        apply Submodule.subset_span
        refine ⟨some i,_,Down.act i g⁻¹,_,Down.act i h⁻¹,?_⟩
        simp [MatrixPair.mul, MatrixPair.adj, (H.action i).star_left, (H.action i).star_right]
      | map _ x =>
        obtain ⟨z,hz,hz'⟩ := H.stable i x g⁻¹
        apply Submodule.subset_span
        refine ⟨none,_,Down.map i z,_,Down.base,?_⟩
        simp [MatrixPair.mul, MatrixPair.adj, ← hz, ← hz',
          (H.action i).star_left, (H.action i).star_right]
    | map i x =>
      cases hb with
      | act _ g =>
        obtain ⟨z,hz,hz'⟩ := H.stable i x g⁻¹
        apply Submodule.subset_span
        refine ⟨none,_,Down.base,_,Down.map i z,?_⟩
        simp [MatrixPair.mul, MatrixPair.adj, hz, hz',
          (H.action i).star_left, (H.action i).star_right]
      | map _ y =>
        obtain ⟨c,hc,hc'⟩ := H.scalar i x y
        have he : ((1,1) : MatrixPair E C none none) ∈ through (maps L R M N) none none :=
          ⟨none,_,Down.base,_,Down.base,by simp [MatrixPair.mul,MatrixPair.adj]⟩
        simp only [MatrixPair.mul, MatrixPair.adj, hc, hc']
        exact (Submodule.span ℂ _).smul_mem c (Submodule.subset_span he)
  gram := by
    intro i j a b ha hb
    change Down L R M N _ _ _ at ha hb
    cases ha with
    | base =>
      cases hb
      simp [H.dimension]
    | act i g =>
      cases hb with
      | act _ h =>
        exact (H.action i).diagrams.gram _ _ ((H.action i).member g) ((H.action i).member h)
    | map i x =>
      cases hb with
      | map _ y =>
        obtain ⟨c,hc,hc'⟩ := H.scalar i y x
        rw [Matrix.trace_mul_comm, Matrix.trace_mul_comm (N i x)ᴴ, hc, hc']
        simp [H.dimension]

def diagrams : MatrixDiagrams E C := H.contractions.diagrams

theorem map_mem (i) (k : K i) : (M i k,N i k) ∈ H.diagrams.hom none (some i) :=
  H.contractions.member _ (Down.map i k)

theorem act_mem (i) (g : J i) : (L i g,R i g) ∈ H.diagrams.hom (some i) (some i) :=
  H.contractions.member _ (Down.act i g)

end SimpleTarget
end Wormholes
