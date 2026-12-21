module

public import Wormholes.SourceSite
public import Wormholes.GermSpacetimeFamily
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# The 𝓧-structure on the empty manifold and its universal property

The empty covering family has a descent datum and exactly one map
between any two descent data. Stack descent transports both facts to
the fiber. If the underlying object is initial, every object in this
fiber is initial in the total category.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory CategoryTheory.Limits Opposite

universe v u v' u' h

section General

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {S : C}
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})

def emptyFamily (S : C) (_ : Empty) : S ⟶ S := 𝟙 S

private def emptyDatum (S : C) : F.DescentData (X := fun _ : Empty => S) (emptyFamily S) where
  obj i := i.elim
  hom _ _ i := i.elim
  pullHom_hom _ _ _ _ _ _ i := i.elim
  hom_self _ _ i := i.elim
  hom_comp _ _ i := i.elim

variable [F.IsStack J] (hs : (⊥ : Sieve S) ∈ J S)

include hs in
theorem emptyDescent :
    (F.toDescentData (X := fun _ : Empty => S) (emptyFamily S)).IsEquivalence := by
  apply F.isEquivalence_toDescentData (J := J)
  rwa [Sieve.ofArrows, Presieve.ofArrows_of_isEmpty, Sieve.generate_bot]

include hs in
theorem fiber_nonempty_of_bot : Nonempty (F.obj (.mk (op S))) := by
  let _ := emptyDescent F hs
  exact ⟨(F.toDescentData _).objPreimage (emptyDatum F S)⟩

@[instance_reducible] def fiberHomUniqueOfBot (x y : F.obj (.mk (op S))) : Unique (x ⟶ y) := by
  let p := F.toDescentData (X := fun _ : Empty => S) (emptyFamily S)
  letI : p.IsEquivalence := emptyDescent F hs
  let a : p.obj x ⟶ p.obj y := {
    hom i := i.elim
    comm _ _ i := i.elim }
  exact ⟨⟨p.preimage a⟩, fun _ => p.map_injective
    (Pseudofunctor.DescentData.hom_ext fun i => i.elim)⟩

def totalInitialOfBot (A : F.CoGrothendieck) (h : (⊥ : Sieve A.base) ∈ J A.base)
    (ha : IsInitial A.base) : IsInitial A := by
  letI : ∀ x y : F.obj (.mk (op A.base)), Unique (x ⟶ y) := fiberHomUniqueOfBot F h
  refine IsInitial.ofUniqueHom (fun B => ⟨ha.to B.base, default⟩) ?_
  intro B f
  exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ (ha.hom_ext _ _) (Subsingleton.elim _ _)

end General

open Wormholes.Spatial.Germ

variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

theorem empty_cover (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) :
    (⊥ : Sieve (Spacetime.empty.{u} smoothModel)) ∈ Spacetime.site smoothModel (Spacetime.empty
      smoothModel) := by
  apply (Spacetime.mem_site_iff _).mpr
  exact fun x => (show ULift.{u} Empty from x).down.elim

def emptyInitial (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) : IsInitial (Spacetime.empty.{u}
    smoothModel) := by
  letI : IsEmpty (Spacetime.empty.{u} smoothModel).space := inferInstanceAs (IsEmpty (ULift.{u} Empty))
  exact IsInitial.ofUniqueHom (fun _ => ⟨isEmptyElim, fun x => isEmptyElim x⟩)
    (fun _ _ => Spacetime.hom_ext fun x => isEmptyElim x)

variable (F : Pseudofunctor (LocallyDiscrete (Spacetime.{u} smoothModel)ᵒᵖ) Cat.{v', u'})
  [F.IsStack (Spacetime.site smoothModel)]

theorem empty_fiber_nonempty : Nonempty (F.obj (.mk (op (Spacetime.empty smoothModel)))) :=
  fiber_nonempty_of_bot F (empty_cover smoothModel)

@[instance_reducible] def emptyFiberHomUnique (x y : F.obj (.mk (op (Spacetime.empty smoothModel)))) : Unique (x ⟶ y) :=
  fiberHomUniqueOfBot F (empty_cover smoothModel) x y

/-- A choice of 𝓧-structure on the empty manifold. -/
def emptyTotal : F.CoGrothendieck :=
  ⟨Spacetime.empty smoothModel, (empty_fiber_nonempty F).some⟩

def emptyTotalInitial : IsInitial (emptyTotal F) :=
  totalInitialOfBot F (emptyTotal F) (empty_cover smoothModel) (emptyInitial smoothModel)

end Wormholes.Source
