module

public import Wormholes.ContractionDiagrams

/-!
# Joining matrix diagrams along rectangular subspaces

Stable rectangular subspaces link two diagram systems. If products with
adjoints land in the first system, the contraction construction joins them
and preserves the first system and the specified rectangular subspaces.
-/

@[expose] public noncomputable section
open Matrix
open scoped Classical

namespace Wormholes

universe u v uι uκ

/-- The family obtained by placing two indexed families on a disjoint union. -/
@[reducible] def joinIx {ι : Type uι} {κ : Type uκ} (E : ι → Type u) (F : κ → Type u) :
    ι ⊕ κ → Type u
  | .inl i => E i
  | .inr j => F j

instance {ι : Type uι} {κ : Type uκ} {E : ι → Type u} {F : κ → Type u}
    [∀ i, Fintype (E i)] [∀ j, Fintype (F j)] (i : ι ⊕ κ) :
    Fintype (joinIx E F i) := by
  cases i with
  | inl i => exact inferInstanceAs (Fintype (E i))
  | inr j => exact inferInstanceAs (Fintype (F j))

namespace MatrixDiagrams

variable {ι : Type uι} {κ : Type uκ}
  {E : ι → Type u} {C : ι → Type v}
  {E' : κ → Type u} {C' : κ → Type v}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)]
  [∀ j, Fintype (E' j)] [∀ j, Fintype (C' j)]
  (matrixDiagrams : MatrixDiagrams E C) (diagrams' : MatrixDiagrams E' C')

/-- Rectangular diagram spaces stable under both systems, whose products with
adjoints reduce to the first system. -/
structure Link where
  maps : ∀ (i : ι) (j : κ),
    Submodule ℂ (Matrix (E i) (E' j) ℂ × Matrix (C i) (C' j) ℂ)
  left : ∀ {i j : ι} {k : κ} (a : MatrixPair E C i j)
    (b : Matrix (E j) (E' k) ℂ × Matrix (C j) (C' k) ℂ),
    a ∈ matrixDiagrams.hom i j → b ∈ maps j k → (a.1*b.1,a.2*b.2) ∈ maps i k
  right : ∀ {i : ι} {j k : κ}
    (a : Matrix (E i) (E' j) ℂ × Matrix (C i) (C' j) ℂ)
    (b : MatrixPair E' C' j k),
    a ∈ maps i j → b ∈ diagrams'.hom j k → (a.1*b.1,a.2*b.2) ∈ maps i k
  reduce : ∀ {i j : ι} {k : κ}
    (a : Matrix (E i) (E' k) ℂ × Matrix (C i) (C' k) ℂ)
    (b : Matrix (E j) (E' k) ℂ × Matrix (C j) (C' k) ℂ),
    a ∈ maps i k → b ∈ maps j k → (a.1*b.1ᴴ,a.2*b.2ᴴ) ∈ matrixDiagrams.hom i j

namespace Link

variable {matrixDiagrams diagrams'} (L : Link matrixDiagrams diagrams')

/-- Directed generators of the joined system. -/
inductive Down : ∀ i j : ι ⊕ κ,
    MatrixPair (joinIx E E') (joinIx C C') i j → Prop
  | base {i j : ι} (a : MatrixPair E C i j) (ha : a ∈ matrixDiagrams.hom i j) :
      Down (.inl i) (.inl j) a
  | top {i j : κ} (a : MatrixPair E' C' i j) (ha : a ∈ diagrams'.hom i j) :
      Down (.inr i) (.inr j) a
  | map {i : ι} {j : κ}
      (a : Matrix (E i) (E' j) ℂ × Matrix (C i) (C' j) ℂ)
      (ha : a ∈ L.maps i j) : Down (.inl i) (.inr j) a

def generators (i j : ι ⊕ κ) :
    Set (MatrixPair (joinIx E E') (joinIx C C') i j) := {a | L.Down i j a}

/-- The directed generators meet the contraction criterion. -/
theorem contractions : Contractions L.generators where
  identity := by
    intro i
    cases i with
    | inl i => exact Down.base _ (matrixDiagrams.identity i)
    | inr j => exact Down.top _ (diagrams'.identity j)
  comp := by
    intro i j k a b ha hb
    change L.Down _ _ _ at ha hb ⊢
    cases ha with
    | base a ha =>
      cases hb with
      | base b hb => exact Down.base _ (matrixDiagrams.comp a b ha hb)
      | map b hb => exact Down.map _ (L.left a b ha hb)
    | top a ha =>
      cases hb with
      | top b hb => exact Down.top _ (diagrams'.comp a b ha hb)
    | map a ha =>
      cases hb with
      | top b hb => exact Down.map _ (L.right a b ha hb)
  reduce := by
    intro i j k a b ha hb
    change L.Down _ _ _ at ha hb
    cases ha with
    | @base i k a ha =>
      cases hb with
      | base b hb =>
        apply Submodule.subset_span
        refine ⟨.inl i,_,Down.base _ (matrixDiagrams.identity i),_,
          Down.base _ (matrixDiagrams.comp a _ ha (matrixDiagrams.dagger b hb)),?_⟩
        simp [MatrixPair.mul,MatrixPair.adj]
    | @top i k a ha =>
      cases hb with
      | top b hb =>
        apply Submodule.subset_span
        refine ⟨.inr i,_,Down.top _ (diagrams'.identity i),_,
          Down.top _ (diagrams'.comp a _ ha (diagrams'.dagger b hb)),?_⟩
        simp [MatrixPair.mul,MatrixPair.adj]
      | @map j _ b hb =>
        apply Submodule.subset_span
        refine ⟨.inl j,_,Down.map _ (L.right b _ hb (diagrams'.dagger a ha)),_,
          Down.base _ (matrixDiagrams.identity j),?_⟩
        simp [MatrixPair.mul,MatrixPair.adj]
    | @map i k a ha =>
      cases hb with
      | top b hb =>
        apply Submodule.subset_span
        refine ⟨.inl i,_,Down.base _ (matrixDiagrams.identity i),_,
          Down.map _ (L.right a _ ha (diagrams'.dagger b hb)),?_⟩
        simp [MatrixPair.mul,MatrixPair.adj]
      | map b hb =>
        apply Submodule.subset_span
        refine ⟨.inl i,_,Down.base _ (matrixDiagrams.identity i),_,
          Down.base _ (L.reduce a b ha hb),?_⟩
        simp [MatrixPair.mul,MatrixPair.adj]
  gram := by
    intro i j a b ha hb
    change L.Down _ _ _ at ha hb
    cases ha with
    | base a ha =>
      cases hb with
      | base b hb => exact matrixDiagrams.gram a b ha hb
    | top a ha =>
      cases hb with
      | top b hb => exact diagrams'.gram a b ha hb
    | map a ha =>
      cases hb with
      | map b hb =>
        rw [Matrix.trace_mul_comm,Matrix.trace_mul_comm a.2ᴴ]
        exact matrixDiagrams.trace_eq _ (L.reduce b a hb ha)

/-- The joined diagram system. -/
def diagrams : MatrixDiagrams (joinIx E E') (joinIx C C') :=
  L.contractions.diagrams

theorem base_mem {i j : ι} (a : MatrixPair E C i j) (ha : a ∈ matrixDiagrams.hom i j) :
    a ∈ L.diagrams.hom (.inl i) (.inl j) :=
  L.contractions.member _ (Down.base a ha)

theorem top_mem {i j : κ} (a : MatrixPair E' C' i j) (ha : a ∈ diagrams'.hom i j) :
    a ∈ L.diagrams.hom (.inr i) (.inr j) :=
  L.contractions.member _ (Down.top a ha)

theorem map_mem {i : ι} {j : κ}
    (a : Matrix (E i) (E' j) ℂ × Matrix (C i) (C' j) ℂ)
    (ha : a ∈ L.maps i j) : a ∈ L.diagrams.hom (.inl i) (.inr j) :=
  L.contractions.member _ (Down.map a ha)

/-- Joining adds no maps to the supplied rectangular subspaces. -/
theorem maps_eq (i : ι) (j : κ) :
    L.diagrams.hom (.inl i) (.inr j) = L.maps i j := by
  apply le_antisymm
  · change Submodule.span ℂ (through L.generators (.inl i) (.inr j)) ≤ _
    apply Submodule.span_le.mpr
    rintro p ⟨k,a,ha,b,hb,rfl⟩
    change L.Down _ _ _ at ha hb
    cases ha with
    | base a ha =>
      cases hb with
      | map b hb => exact L.left _ b (matrixDiagrams.dagger a ha) hb
  · intro a ha
    exact L.map_mem a ha

/-- The first diagram system is preserved exactly. -/
theorem base_eq (i j : ι) :
    L.diagrams.hom (.inl i) (.inl j) = matrixDiagrams.hom i j := by
  apply le_antisymm
  · change Submodule.span ℂ (through L.generators (.inl i) (.inl j)) ≤ _
    apply Submodule.span_le.mpr
    rintro p ⟨k,a,ha,b,hb,rfl⟩
    change L.Down _ _ _ at ha hb
    cases ha with
    | base a ha =>
      cases hb with
      | base b hb => exact matrixDiagrams.comp _ b (matrixDiagrams.dagger a ha) hb
  · intro a ha
    exact L.base_mem a ha

end Link
end MatrixDiagrams
end Wormholes
