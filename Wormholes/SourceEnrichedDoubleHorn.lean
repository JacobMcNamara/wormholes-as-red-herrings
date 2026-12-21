module

public import Wormholes.SourceEnrichedHorn

/-!
# Relative filling with two faces missing

An arrow from a fixed vertex to a second vertex is prescribed only on
the faces containing both. In dimension at least two this still admits
a relative Kan filler. First fill a horn in one missing face, then an
ordinary horn in the simplex.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Horn

open CategoryTheory Opposite SSet HomotopicalAlgebra SimplexCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

variable {X Y : SSet.{u}} {n m : ℕ}

/-- The intersection of the face opposite `j` with the face opposite
`j.succAbove t`, viewed from the latter face. -/
def cross (j : Fin (n + 3)) (t : Fin (n + 2)) : ⦋n⦌ ⟶ ⦋n + 1⦌ :=
  factor_δ (δ t ≫ δ j) (j.succAbove t)

@[reassoc]
theorem cross_spec (j : Fin (n + 3)) (t : Fin (n + 2)) :
    cross j t ≫ δ (j.succAbove t) = δ t ≫ δ j := by
  apply factor_δ_spec
  intro x e
  exact t.succAbove_ne x (Fin.succAbove_right_injective (p := j) e)

theorem factor_cross {j : Fin (n + 3)} {t : Fin (n + 2)} {a b : ⦋m⦌ ⟶ ⦋n + 1⦌}
    (e : a ≫ δ j = b ≫ δ (j.succAbove t)) :
    ∃ u : ⦋m⦌ ⟶ ⦋n⦌, u ≫ δ t = a ∧ u ≫ cross j t = b := by
  have h : factor_δ a t ≫ δ t = a := by
    apply factor_δ_spec
    intro x hx
    apply (j.succAbove t).succAbove_ne (b.toOrderHom x)
    change (b ≫ δ (j.succAbove t)).toOrderHom x = _
    rw [← e]
    exact congrArg j.succAbove hx
  refine ⟨_,h,(cancel_mono (δ (j.succAbove t))).mp ?_⟩
  rw [Category.assoc,cross_spec,← Category.assoc,h,e]

theorem map_comp (X : SSet.{u}) {p : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (b : ⦋n⦌ ⟶ ⦋p⦌)
    (x : X _⦋p⦌) : X.map a.op (X.map b.op x) = X.map (a ≫ b).op x := by
  rw [op_comp,X.map_comp]
  rfl

theorem naturality (f : X ⟶ Y) (a : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) :
    f.app _ (X.map a.op x) = Y.map a.op (f.app _ x) :=
  ConcreteCategory.congr_hom (f.naturality a.op) x

variable {k j : Fin (n + 3)} (f : X ⟶ Y) [Fibration f]
  (x : ∀ i, i ≠ k ∧ i ≠ j → X _⦋n + 1⦌) (h : Matching X x)
  (y : Y _⦋n + 2⦌) (e : ∀ i hi, f.app _ (x i hi) = Y.δ i y)

include h e in
private theorem first (hj : j ≠ k) :
    ∃ z : X _⦋n + 1⦌, (∀ i hi (m : ℕ) (a b : ⦋m⦌ ⟶ ⦋n + 1⦌),
      a ≫ δ j = b ≫ δ i → X.map a.op z = X.map b.op (x i hi)) ∧ f.app _ z = Y.δ j y := by
  obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq hj.symm
  have good (t : Fin (n + 2)) (ht : t ≠ s) : j.succAbove t ≠ k ∧ j.succAbove t ≠ j :=
    ⟨fun a => ht (Fin.succAbove_right_injective (a.trans hs.symm)),j.succAbove_ne t⟩
  let z t ht := X.map (cross j t).op (x (j.succAbove t) (good t ht))
  obtain ⟨u,hu,he⟩ := (fills_iff f).mpr inferInstance z (by
    intro r hr t ht m a b hab
    unfold z
    rw [map_comp,map_comp]
    apply h
    rw [Category.assoc,Category.assoc,cross_spec,cross_spec,← Category.assoc,
      ← Category.assoc,hab]) (Y.δ j y) (by
      intro t ht
      unfold z
      rw [naturality,e,SimplicialObject.δ_def,SimplicialObject.δ_def,SimplicialObject.δ_def,
        map_comp,map_comp,cross_spec])
  refine ⟨u,?_,he⟩
  intro i hi m a b hab
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hi.2
  have ht : t ≠ s := fun ht => hi.1 ((congrArg j.succAbove ht).trans hs)
  obtain ⟨d,rfl,rfl⟩ := factor_cross hab
  rw [← map_comp,← map_comp]
  exact congrArg (X.map d.op) (hu t ht)

include h e in
theorem double (hj : j ≠ k) :
    ∃ z : X _⦋n + 2⦌, (∀ i hi, X.δ i z = x i hi) ∧ f.app _ z = y := by
  obtain ⟨u,hu,he⟩ := first f x h y e hj
  let t (i : Fin (n + 3)) (hi : i ≠ k) := if h' : i = j then u else x i ⟨hi,h'⟩
  obtain ⟨z,hz,hf⟩ := (fills_iff f).mpr inferInstance t (by
    intro i hi l hl m a b hab
    by_cases h₁ : i = j
    · subst i
      by_cases h₂ : l = j
      · subst l
        rw [(cancel_mono _).mp hab]
      · simpa only [t,dite_eq_left rfl,dite_eq_right h₂] using hu l ⟨hl,h₂⟩ m a b hab
    · by_cases h₂ : l = j
      · subst l
        simpa only [t,dite_eq_left rfl,dite_eq_right h₁] using (hu i ⟨hi,h₁⟩ m b a hab.symm).symm
      · simpa only [t,dite_eq_right h₁,dite_eq_right h₂] using h i ⟨hi,h₁⟩ l ⟨hl,h₂⟩ m a b hab)
    y (by
      intro i hi
      by_cases h₁ : i = j
      · subst i
        simpa only [t,dite_eq_left rfl] using he
      · simpa only [t,dite_eq_right h₁] using e i ⟨hi,h₁⟩)
  exact ⟨z,fun i hi => by rw [hz i hi.1]; exact dite_eq_right hi.2,hf⟩

end Wormholes.Source.Horn
