module

public import Wormholes.GluingMatchedPairs

/-!
# The shape of the matching of boundary components

Each edge has two different positions and a boundary isomorphism from
one component to the other with its arrow of time reversed. The mate of every target
component occurs in the source, even when there are no internal edges.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace GluingDiagram.Decomposition

variable (hermitianData)

theorem sum_reverseArrowOfTime_index (A B : Boundary.{w} Component) :
    (eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime A B).symm).indexEquiv = Equiv.refl _ := by
  let X := (hermitianData.dual A).sum (hermitianData.dual B)
  let Y := hermitianData.dual (A.sum B)
  have hi : ∀ i : X.Index, X.piece i = Y.piece i := by rintro (i|i) <;> rfl
  have he : (show X ⟶ Y from Boundary.pointwise X.piece Y.piece (fun i => eqToHom (hi i))) =
      eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime A B).symm :=
    Boundary.pointwise_eqToHom X.piece Y.piece hi
  erw [← he]
  rfl

theorem eta_index (A : Boundary.{w} Component) : (hermitianData.eta A).indexEquiv = Equiv.refl _ := by
  let X := hermitianData.dual (hermitianData.dual A)
  have hi : ∀ i : A.Index, A.piece i = X.piece i :=
    fun i => (Functor.congr_obj hermitianData.reverseArrowOfTime_sq (A.piece i)).symm
  have he : (show A ⟶ X from Boundary.pointwise A.piece X.piece (fun i => eqToHom (hi i))) =
      hermitianData.eta A := Boundary.pointwise_eqToHom A.piece X.piece hi
  rw [← he]
  rfl

theorem exchange_index (X : Boundary.{w} Component) (i : X.Index ⊕ X.Index) :
    (exchange hermitianData X).indexEquiv i = i.swap := by
  change (eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime X (hermitianData.dual X)).symm).indexEquiv
    (Sum.map id (hermitianData.eta X).indexEquiv i.swap) = _
  rw [sum_reverseArrowOfTime_index, eta_index]
  cases i <;> rfl

variable {hermitianData} (r : Decomposition hermitianData A B)

private theorem transport_index (f : A ⟶ X) (m : A ⟶ hermitianData.dual A) (n : X ⟶ hermitianData.dual X)
    (h : m ≫ hermitianData.inverseDualIso f = f ≫ n) (i : A.Index) : f.indexEquiv (m.indexEquiv i) =
      n.indexEquiv (f.indexEquiv i) :=
  congrArg (fun g : A ⟶ hermitianData.dual X => g.indexEquiv i) h

theorem mate_index (i : A.Index ⊕ B.Index) :
    r.arrange.indexEquiv (r.mate.indexEquiv i) = (r.arrange.indexEquiv i).swap := by
  have h : r.mate ≫ hermitianData.inverseDualIso r.arrange =
      r.arrange ≫ exchange hermitianData (B.sum r.inside) := by
    rw [mate, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact (transport_index r.arrange r.mate _ h i).trans
    (exchange_index hermitianData (B.sum r.inside) (r.arrange.indexEquiv i))

theorem mate_ne (i : A.Index ⊕ B.Index) : r.mate.indexEquiv i ≠ i := by
  intro h
  have k := r.mate_index i
  rw [h] at k
  have hn {D : Type w} (j : D ⊕ D) : j ≠ j.swap := by cases j <;> nofun
  exact hn _ k

theorem arrange_target (i : B.Index) : r.arrange.indexEquiv (Sum.inr i) = Sum.inr (Sum.inl i) := by
  change Sum.inr ((eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime B r.inside).symm).indexEquiv
    (Sum.inl i)) = _
  rw [sum_reverseArrowOfTime_index]
  rfl

theorem mate_target (i : B.Index) : ∃ j : A.Index, r.mate.indexEquiv (Sum.inr i) = Sum.inl j := by
  have h := r.mate_index (Sum.inr i)
  erw [r.arrange_target i] at h
  cases he : r.mate.indexEquiv (Sum.inr i) with
  | inl j => exact ⟨j, rfl⟩
  | inr k =>
    erw [he,r.arrange_target k] at h
    cases h

end GluingDiagram.Decomposition

end Wormholes.Spatial.Germ.Outward
