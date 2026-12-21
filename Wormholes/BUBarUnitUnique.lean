module

public import Wormholes.BUBarTensorUnique

/-!
# Uniqueness of the unit comparison

Left unit coherence determines the unit map tensored with the identity
of the conjugate unit. Transport this last factor to the unit itself
and use naturality of the right unitor to recover the unit map.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TensorPresentation

variable {K : Type*} [Category* K] (T : TensorPresentation K) (J : K → Prop)
  (endofunctor : K ⥤ K) {u v : T.one ≅ endofunctor.obj T.one}
  (m n : ∀ X Y, T.obj (endofunctor.obj X) (endofunctor.obj Y) ≅ endofunctor.obj (T.obj X Y))

/-- Agreement of the tensor maps on the single pair of units already
forces agreement of the unit isomorphisms. -/
theorem bar_unit_unique_of_one (d : T.BarDiagrams J endofunctor u m) (d' : T.BarDiagrams J endofunctor v n)
    (h₀ : J T.one) (h : (m T.one T.one).hom = (n T.one T.one).hom) : u = v := by
  have hl := (d.left h₀).symm.trans (d'.left h₀)
  rw [h] at hl
  have ht := (cancel_mono ((n T.one T.one).hom ≫ endofunctor.map (T.left T.one).inv)).mp hl
  have he := congrArg (fun z => T.map (𝟙 T.one) u.hom ≫ z ≫
    T.map (𝟙 (endofunctor.obj T.one)) u.inv) ht
  simp only [← T.comp, Category.id_comp, Category.comp_id, Iso.hom_inv_id] at he
  apply Iso.ext
  apply (cancel_epi (T.right T.one).inv).mp
  rw [← T.right_nat, ← T.right_nat, he]

/-- In particular, the same tests that determine the tensor comparison
also determine the unit when the unit belongs to the test family. -/
theorem bar_unit_unique [endofunctor.Full] (e : 𝟭 K ≅ endofunctor ⋙ endofunctor) (hG : ∀ {A}, J A →
    J (endofunctor.obj A))
    (s : T.TensorTests J) (d : T.BarDiagrams J endofunctor u m) (d' : T.BarDiagrams J endofunctor v n)
    (h₀ : J T.one) (h : ∀ {A B}, J A → J B → (m A B).hom = (n A B).hom) : u = v :=
  T.bar_unit_unique_of_one J endofunctor m n d d' h₀
    (T.bar_tensor_hom_unique J endofunctor m n e hG s d d' h T.one T.one)

end Wormholes.TensorPresentation
