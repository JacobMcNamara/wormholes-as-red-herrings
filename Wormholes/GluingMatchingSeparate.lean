module

public import Wormholes.GluingComponentTests
public import Wormholes.GluingBoundaryMaps

/-!
# Distinguishing changes of boundary identification by test maps

Signed representables test each label on its identity. Even if every
family of test maps is required to agree on two opposite copies of a boundary,
the tests still distinguish all incoming changes of boundary identification.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace BoundaryTest

variable (hermitianData) (K : Component)

/-- A component of A and an isomorphism from K to that component. -/
abbrev At (A : Boundary.{w} Component) := Σ i : A.Index, K ⟶ A.piece i

/-- Choosing a component of A ⊔ A^∨ amounts to choosing a component of A
and specifying whether its arrow of time is reversed. The isomorphism
from K is to the component with the indicated arrow of time. -/
def signedAt (A : Boundary.{w} Component) : At K (A.sum (hermitianData.dual A)) ≃
    Σ i : A.Index, Signed hermitianData K (A.piece i) where
  toFun
    | ⟨.inl i, f⟩ => ⟨i, ⟨.inl f⟩⟩
    | ⟨.inr i, f⟩ => ⟨i, ⟨.inr f⟩⟩
  invFun
    | ⟨i, ⟨.inl f⟩⟩ => ⟨.inl i, f⟩
    | ⟨i, ⟨.inr f⟩⟩ => ⟨.inr i, f⟩
  left_inv := by rintro ⟨i|i, f⟩ <;> rfl
  right_inv := by rintro ⟨i, ⟨f|f⟩⟩ <;> rfl

/-- Test all boundary components using one Boolean function on the signed flags. -/
def mark (q : (Σ i : A.Index, Signed hermitianData K (A.piece i)) → (signed hermitianData K).target) :
    (signed hermitianData K).Maps A :=
  fun i => ↾fun x => q ⟨i,x⟩

theorem mark_at (q : (Σ i : A.Index, Signed hermitianData K (A.piece i)) → (signed hermitianData K).target)
    (s : At K (A.sum (hermitianData.dual A))) :
    (signed hermitianData K).asOutgoing (mark hermitianData K q) (mark hermitianData K q) s.1 ⟨.inl s.2⟩ =
      q (signedAt hermitianData K A s) := by
  rcases s with ⟨i|i, f⟩ <;> rfl

private theorem separates {Z : Type*} {a b : Z}
    (h : ∀ q : Z → (signed hermitianData K).target, q a = q b) : a = b := by
  classical
  by_contra hab
  have hh := h (fun x => if x = b then ⟨true⟩ else ⟨false⟩)
  simp [hab] at hh
  cases hh

variable {hermitianData K}

theorem relabel_ext {f g : A ⟶ B}
    (h : ∀ i, (⟨f.indexEquiv i, (f.onPiece i).hom⟩ : At (A.piece i) B) =
      ⟨g.indexEquiv i, (g.onPiece i).hom⟩) : f = g := by
  have he : f.indexEquiv = g.indexEquiv := Equiv.ext fun i => congrArg Sigma.fst (h i)
  obtain ⟨e,a⟩ := f
  obtain ⟨e',b⟩ := g
  cases he
  exact Boundary.ComponentwiseIso.ext_onPiece fun i => Iso.ext (eq_of_heq (Sigma.mk.inj (h i)).2)

theorem signed_eval (f : A ⟶ B) (i : A.Index) (x : (signed hermitianData (A.piece i)).Maps B) :
    pull (signed hermitianData (A.piece i)).componentFunctor f x i ⟨.inl (𝟙 _)⟩ =
      x (f.indexEquiv i) ⟨.inl (f.onPiece i).hom⟩ := by
  change x (f.indexEquiv i) ⟨.inl ((𝟙 _) ≫ (f.onPiece i).hom)⟩ = _
  rw [Category.id_comp]

theorem signed_ext (hermitianData : Boundary.HermitianData Component) {f g : A ⟶ B}
    (h : ∀ (K : Component) (x : (signed hermitianData K).Maps B),
      pull (signed hermitianData K).componentFunctor f x = pull (signed hermitianData K).componentFunctor g
        x) : f = g := by
  apply relabel_ext
  intro i
  have hs : (⟨f.indexEquiv i, ULift.up (.inl (f.onPiece i).hom)⟩ :
      Σ j : B.Index, Signed hermitianData (A.piece i) (B.piece j)) =
      ⟨g.indexEquiv i, ULift.up (.inl (g.onPiece i).hom)⟩ := by
    apply separates hermitianData (A.piece i)
    intro q
    let x := mark hermitianData (A.piece i) (A := B) q
    have e := types_congr_hom (congrFun (h (A.piece i) x) i) ⟨.inl (𝟙 _)⟩
    rw [signed_eval, signed_eval] at e
    exact e
  have he := congrArg (signedAt hermitianData (A.piece i) B).symm hs
  exact (show Function.Injective (fun s : At (A.piece i) B =>
    (⟨.inl s.1, s.2⟩ : At (A.piece i) (B.sum (hermitianData.dual B)))) from by
      rintro ⟨j, a⟩ ⟨k, b⟩ e
      obtain rfl := Sum.inl.inj (Sigma.mk.inj e).1
      exact congrArg (Sigma.mk j) (eq_of_heq (Sigma.mk.inj e).2)) he

/-- Even the constrained families of test maps of opposite copies separate changes
of boundary labels. -/
theorem signed_asOutgoing_ext {f g : A ⟶ B.sum (hermitianData.dual B)}
    (h : ∀ (K : Component) (x : (signed hermitianData K).Maps B),
      pull (signed hermitianData K).componentFunctor f ((signed hermitianData K).asOutgoing x x) =
        pull (signed hermitianData K).componentFunctor g ((signed hermitianData K).asOutgoing x x)) : f = g := by
  apply relabel_ext
  intro i
  apply (signedAt hermitianData (A.piece i) B).injective
  apply separates hermitianData (A.piece i)
  intro q
  let x := mark hermitianData (A.piece i) (A := B) q
  have e := types_congr_hom (congrFun (h (A.piece i) x) i) ⟨.inl (𝟙 _)⟩
  rw [signed_eval, signed_eval] at e
  exact (mark_at hermitianData (A.piece i) q ⟨f.indexEquiv i, (f.onPiece i).hom⟩).symm.trans
    (e.trans (mark_at hermitianData (A.piece i) q ⟨g.indexEquiv i, (g.onPiece i).hom⟩))

end BoundaryTest

theorem GluingDiagram.reindex_injective (hermitianData : Boundary.HermitianData Component) :
    Function.Injective (GluingDiagram.reindex hermitianData (A := A) (B := B)) := by
  intro f g e
  apply BoundaryTest.signed_ext hermitianData
  intro K x
  have hd : (GluingDiagram.reindex hermitianData f).rel (BoundaryTest.signed hermitianData K)
      (pull (BoundaryTest.signed hermitianData K).componentFunctor g x) x := by rw [e]; rfl
  exact hd

end Wormholes.Spatial.Germ.Outward
