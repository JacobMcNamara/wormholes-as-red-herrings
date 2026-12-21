module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Elementwise relative horn filling

For comparisons across universes and for nerves, it is useful to use
an elementwise version of the Kan lifting property. Express face
compatibility by agreement under *all* common further restrictions.
This is equivalent to Mathlib's condition by the Yoneda lemma.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Horn

open CategoryTheory Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

variable {X Y : SSet.{u}} {n : ℕ} {p : Fin (n + 2) → Prop}

def Matching (X : SSet.{u}) (x : ∀ i, p i → X _⦋n⦌) : Prop :=
  ∀ i hi j hj (m : ℕ) (a b : ⦋m⦌ ⟶ ⦋n⦌),
    a ≫ SimplexCategory.δ i = b ≫ SimplexCategory.δ j →
    X.map a.op (x i hi) = X.map b.op (x j hj)

variable {k : Fin (n + 2)}

theorem of_hom (t : (Λ[n + 1,k] : SSet) ⟶ X) :
    Matching X (fun i (hi : i ≠ k) => yonedaEquiv (horn.ι k i hi ≫ t)) := by
  intro i hi j hj m a b e
  rw [yonedaEquiv_naturality,yonedaEquiv_naturality,← Category.assoc,← Category.assoc]
  have h : stdSimplex.map a ≫ horn.ι.{u} k i hi = stdSimplex.map b ≫ horn.ι k j hj := by
    rw [← cancel_mono (Subcomplex.ι _),Category.assoc,Category.assoc,horn.ι_ι,horn.ι_ι]
    change stdSimplex.map a ≫ stdSimplex.map (SimplexCategory.δ i) =
      stdSimplex.map b ≫ stdSimplex.map (SimplexCategory.δ j)
    rw [← stdSimplex.map_comp,← stdSimplex.map_comp,e]
  rw [h]

theorem compatible (x : ∀ i, i ≠ k → X _⦋n⦌) (h : Matching X x) :
    horn.IsCompatible (fun i hi => yonedaEquiv.symm (x i hi)) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [horn.isCompatible_iff]
    intro i j hi hj hij
    rw [stdSimplex.δ_comp_yonedaEquiv_symm,stdSimplex.δ_comp_yonedaEquiv_symm]
    apply congrArg _
    apply h
    obtain ⟨i,rfl⟩ := i.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hij)
    obtain ⟨j,rfl⟩ := j.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hij)
    rw [Fin.pred_succ,Fin.castPred_castSucc,SimplexCategory.δ_comp_δ (by grind)]

def Fills (f : X ⟶ Y) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃k : Fin (n + 2)⦄ (x : ∀ i, i ≠ k → X _⦋n⦌), Matching X x →
    ∀ y : Y _⦋n + 1⦌, (∀ i hi, f.app _ (x i hi) = Y.δ i y) →
      ∃ z : X _⦋n + 1⦌, (∀ i hi, X.δ i z = x i hi) ∧ f.app _ z = y

theorem fills_iff (f : X ⟶ Y) : Fills f ↔ Fibration f := by
  constructor
  · intro h
    rw [modelCategoryQuillen.fibration_iff]
    intro _ _ _ hf
    simp only [modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hf
    obtain ⟨n,⟨k⟩⟩ := hf
    refine ⟨fun {t b} sq => ?_⟩
    obtain ⟨z,hz,e⟩ := h _ (of_hom t) (yonedaEquiv b) (by
      intro i hi
      rw [← yonedaEquiv_comp,Category.assoc,sq.w,← Category.assoc,horn.ι_ι,
        stdSimplex.yonedaEquiv_δ_comp])
    refine ⟨⟨{ l := yonedaEquiv.symm z, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply horn.hom_ext'
      intro i hi
      rw [← Category.assoc,horn.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm,hz i hi,
        Equiv.symm_apply_apply]
    · rw [yonedaEquiv_symm_comp,e,Equiv.symm_apply_apply]
  · intro hf n k x h y e
    obtain ⟨t,ht,hf'⟩ := (compatible x h).exists_lift f (yonedaEquiv.symm y)
      (fun i hi => by rw [yonedaEquiv_symm_comp,e,stdSimplex.δ_comp_yonedaEquiv_symm])
    refine ⟨yonedaEquiv t,fun i hi => ?_,?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp,ht i hi,Equiv.apply_symm_apply]
    · rw [← yonedaEquiv_comp,hf',Equiv.apply_symm_apply]

/-- A relative lifting problem can be solved after identifying
its source degreewise and embedding its target. The simplicial sets
on the two sides of the comparison may live in different universes. -/
theorem fibration_of_comparison {X' Y' : SSet.{v}} (f : X ⟶ Y) (g : X' ⟶ Y')
    [Fibration g] (a : ∀ n, X.obj n ≃ X'.obj n) (b : ∀ n, Y.obj n → Y'.obj n)
    (hb : ∀ n, Function.Injective (b n))
    (ha : ∀ {m n} (u : m ⟶ n) x, a n (X.map u x) = X'.map u (a m x))
    (hc : ∀ {m n} (u : m ⟶ n) y, b n (Y.map u y) = Y'.map u (b m y))
    (e : ∀ n x, b n (f.app n x) = g.app n (a n x)) : Fibration f := by
  rw [← fills_iff]
  intro n k x h y hy
  obtain ⟨z,hz,he⟩ := (fills_iff g).mpr inferInstance (fun i hi => a _ (x i hi)) (by
    intro i hi j hj m u v eq
    rw [← ha,← ha,h i hi j hj m u v eq]) (b _ y) (by
      intro i hi
      rw [← e,hy]
      exact hc _ _)
  refine ⟨(a _).symm z,fun i hi => (a _).injective ?_,hb _ ?_⟩
  · change a _ (X.map (SimplexCategory.δ i).op _) = _
    rw [ha,Equiv.apply_symm_apply]
    exact hz i hi
  · rw [e,Equiv.apply_symm_apply,he]

end Wormholes.Source.Horn
