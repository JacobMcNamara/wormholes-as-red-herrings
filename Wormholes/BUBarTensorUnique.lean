module

public import Wormholes.BUBarFromTests

/-!
# Uniqueness of the tensor comparison from its values on test objects

Naturality reduces equality after precomposition with a pair of conjugate
test arrows to the equality on their sources. The two-factor test then
gives equality on arbitrary objects, even for different unit comparisons.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TensorPresentation

variable {K : Type*} [Category* K] (T : TensorPresentation K) (J : K → Prop)
  (endofunctor : K ⥤ K) [endofunctor.Full] {u v : T.one ≅ endofunctor.obj T.one}
  (m n : ∀ X Y, T.obj (endofunctor.obj X) (endofunctor.obj Y) ≅ endofunctor.obj (T.obj X Y))
  (e : 𝟭 K ≅ endofunctor ⋙ endofunctor) (hG : ∀ {A}, J A → J (endofunctor.obj A))
  (s : T.TensorTests J) (d : T.BarDiagrams J endofunctor u m) (d' : T.BarDiagrams J endofunctor v n)

include e hG s d d'

/-- Equality of the forward maps on tests extends to every pair of objects. -/
theorem bar_tensor_hom_unique
    (h : ∀ {A B}, J A → J B → (m A B).hom = (n A B).hom) (X Y : K) :
    (m X Y).hom = (n X Y).hom := by
  refine T.bar_ext_two J endofunctor e hG s.pair _ _ ?_
  intro A B hA hB a b
  rw [d.natural, d'.natural, h hA hB]

/-- The comparisons as families of isomorphisms are determined by the
forward maps on the test objects. -/
theorem bar_tensor_unique
    (h : ∀ {A B}, J A → J B → (m A B).hom = (n A B).hom) : m = n := by
  funext X Y
  exact Iso.ext (T.bar_tensor_hom_unique J endofunctor m n e hG s d d' h X Y)

theorem bar_tensor_eq_iff :
    m = n ↔ ∀ {A B}, J A → J B → (m A B).hom = (n A B).hom := by
  refine ⟨?_, T.bar_tensor_unique J endofunctor m n e hG s d d'⟩
  rintro rfl A B _ _
  rfl

end Wormholes.TensorPresentation
