module

public import Wormholes.SourceExistingCover

/-!
# Descent properties used for gluing

In the groupoid case, on a cover by two monomorphisms, we require
the restriction functor to descent data to be full and essentially
surjective. The identification on the overlap is part of the datum.
Faithfulness is required only for disjoint covers. We prove these
properties for stacks of groupoids and for the path groupoids of
sheaves of spaces.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory Opposite

universe v u v' u'
variable {C : Type u} [Category.{v} C]

/-- Consequences of descent in dimensions zero and one. -/
class FullDescent (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v',u'})
    (J : GrothendieckTopology C) : Prop where
  inhabited : ∀ {S : C}, (⊥ : Sieve S) ∈ J S → Nonempty (F.obj (.mk (op S)))
  unique : ∀ {S : C}, (⊥ : Sieve S) ∈ J S →
    ∀ x y : F.obj (.mk (op S)), Nonempty (Unique (x ⟶ y))
  effective : ∀ {S O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S} [∀ i, Mono (f i)]
    {p : O ⟶ X false} {q : O ⟶ X true} (sq : IsPullback p q (f false) (f true)),
    Sieve.ofArrows X f ∈ J S → ∀ (x : ∀ i, F.obj (.mk (op (X i))))
      (a : (F.map p.op.toLoc).toFunctor.obj (x false) ⟶ (F.map q.op.toLoc).toFunctor.obj (x true)),
    ∃ (z : F.obj (.mk (op S))) (t : ∀ i, x i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z),
      (F.map p.op.toLoc).toFunctor.map (t false) ≫
        ((F.toDescentData f).obj z).hom (p ≫ f false) p q rfl sq.w.symm =
      a ≫ (F.map q.op.toLoc).toFunctor.map (t true)
  full : ∀ {S O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S} [∀ i, Mono (f i)]
    {p : O ⟶ X false} {q : O ⟶ X true} (sq : IsPullback p q (f false) (f true)),
    Sieve.ofArrows X f ∈ J S → ∀ {z z' : F.obj (.mk (op S))}
      (d : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj z ⟶ (F.map (f i).op.toLoc).toFunctor.obj z'),
    Binary.Matches sq (D := (F.toDescentData f).obj z) (E := (F.toDescentData f).obj z') d →
    ∃ a : z ⟶ z', ∀ i, (F.map (f i).op.toLoc).toFunctor.map a = d i
  disjoint : ∀ {S O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S} [∀ i, Mono (f i)]
    {p : O ⟶ X false} {q : O ⟶ X true}, IsPullback p q (f false) (f true) →
    Sieve.ofArrows X f ∈ J S → (⊥ : Sieve O) ∈ J O →
    ∀ {z z' : F.obj (.mk (op S))} {a b : z ⟶ z'},
      (∀ i, (F.map (f i).op.toLoc).toFunctor.map a = (F.map (f i).op.toLoc).toFunctor.map b) →
      a = b

namespace FullDescent

open Binary
variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v',u'}}
  {J : GrothendieckTopology C} [FullDescent F J]
  [∀ Y : C, IsGroupoid (F.obj (.mk (op Y)))]
  {S O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S} [∀ i, Mono (f i)]
  {p : O ⟶ X false} {q : O ⟶ X true}
  (sq : IsPullback p q (f false) (f true)) (hf : Sieve.ofArrows X f ∈ J S)
  (x : ∀ i, F.obj (.mk (op (X i)))) (w : F.obj (.mk (op O)))
  (b : w ⟶ (F.map p.op.toLoc).toFunctor.obj (x false))
  (c : w ⟶ (F.map q.op.toLoc).toFunctor.obj (x true))

include sq hf in
theorem glued_square :
    ∃ (z : F.obj (.mk (op S))) (t : ∀ i, x i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z),
      leg p b ≫ leg (f false) (t false) = leg q c ≫ leg (f true) (t true) := by
  obtain ⟨z,t,ht⟩ := effective (F := F) sq hf x (inv b ≫ c)
  refine ⟨z,t,(square_iff sq x w b c z t).mpr ?_⟩
  erw [ht,Category.assoc,IsIso.hom_inv_id_assoc]

end FullDescent

end Wormholes.Source
