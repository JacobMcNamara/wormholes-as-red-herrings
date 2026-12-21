module

public import Wormholes.SourceEnrichedSite
public import Wormholes.SourceEnrichedRestrictions
public import Wormholes.SourceEnrichedDisjoint
public import Wormholes.SourceHigherGerm
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Terminal

/-!
# Fibrant simplicial groupoid presentations on the smooth site

Take a simplicial diagram of split groupoid-valued presheaves with
constant objects. The objects and each degree of the identifications
form ordinary sheaves. We require lifting of isomorphisms on open
restrictions in degree zero, and Kan fibrations on spaces of
identifications when restricting along monomorphisms.

The degree-zero groupoids form a stack by descent. The spaces of
identifications are Kan complexes by restriction to the empty manifold.
This gives both the stack and its lift spaces from one diagram.

These are explicit conditions on a presentation. No representation
theorem for arbitrary higher sheaves or strictification of additional
unitary data is asserted here.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ
open scoped Simplicial SSet.modelCategoryQuillen

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

local notation "opZero" => op ⦋0⦌

/-- A fibrant, degreewise sheaf presentation by simplicial groupoids.
The two lifting properties are imposed on the unglued presheaves. -/
structure SmoothPresentation (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) where
  diagram : EnrichedDiagram.{_,u,u',v'} (Spacetime.{u} smoothModel)
  objects : Presheaf.IsSheaf (Spacetime.site smoothModel) (diagram.value.obj opZero ⋙ Cat.objects)
  [arrows : ∀ n, (diagram.value.obj n).toPseudofunctor'.IsPrestack (Spacetime.site smoothModel)]
  isofibration : ∀ (S : Spacetime.{u} smoothModel) (U : Opens S.space),
    Change.LiftsChanges (diagram.value.obj opZero) (S.incl U)
  fibrant : diagram.Fibrant

attribute [instance] SmoothPresentation.arrows

namespace SmoothPresentation

variable (A : SmoothPresentation.{u,v,h,v',u'} smoothModel)

local notation "diagram" => A.diagram

/-- The object sheaf is unchanged in higher degrees. -/
theorem objects_isSheaf (n : SimplexCategoryᵒᵖ) :
    Presheaf.IsSheaf (Spacetime.site smoothModel) ((diagram).value.obj n ⋙ Cat.objects) := by
  let a := Functor.whiskerRight ((diagram).value.map (SimplexCategory.isTerminalZero.op.to n))
    Cat.objects
  have : IsIso a := (NatTrans.isIso_iff_isIso_app a).mpr
    (fun X => (isIso_iff_bijective _).mpr ((diagram).objects n X))
  exact (Presheaf.isSheaf_of_iso_iff (asIso a)).mp A.objects

/-- The ordinary stack on the actual vertices. -/
def stack : SmoothStack.{u,v,h,v',u'} smoothModel where
  value := ((diagram).value.obj opZero).toPseudofunctor'
  groupoids X := (diagram).groupoids opZero X
  descent := Change.stack_on_opens A.objects A.isofibration

/-- A map of the empty manifold has a contractible identification
space. In this presentation it is even terminal as a simplicial set. -/
def terminal_of_empty {X Y : (diagram).Total opZero} (f : X.base ⟶ Y.base)
    (h : (⊥ : Sieve X.base) ∈ Spacetime.site smoothModel X.base) :
    Limits.IsTerminal ((diagram).identifications f) := by
  apply CategoryTheory.Functor.isTerminal
  intro n
  refine (Limits.Types.isTerminalEquivUnique _).symm ?_
  let hX := ((diagram).constant n).obj X
  let hY := ((diagram).constant n).obj Y
  let e := homOverEquiv (X := hX) (Y := hY) f
  let u := uniqueOfEmptyCover (F := ((diagram).value.obj n).toPseudofunctor') h hX.fiber
    ((((diagram).value.obj n).toPseudofunctor'.map f.op.toLoc).toFunctor.obj hY.fiber)
  exact @Equiv.unique _ _ u e.symm

theorem kan {X Y : (diagram).Total opZero} (f : X.base ⟶ Y.base) :
    ((diagram).identifications f).KanComplex := by
  let W := emptyTotal A.stack.value
  let g : W ⟶ X := (emptyTotalInitial A.stack.value).to X
  have hm : Mono g.base :=
    Spacetime.mono_of_injective g.base (fun x => (show ULift.{u} Empty from x).down.elim)
  exact (HomotopicalAlgebra.isFibrant_iff_of_isTerminal
    ((diagram).restrict (Z := Y) (f := f) g rfl)
    (A.terminal_of_empty (X := W) (Y := Y) (g.base ≫ f) (empty_cover smoothModel))).mpr
      (A.fibrant g f hm)

/-- All identification of the 𝓧-structures, including their higher simplices. -/
def liftSpaces : A.stack.LiftSpaces :=
  (diagram).lifts A.fibrant (fun {_ _} f => A.kan f)

end SmoothPresentation
end Wormholes.Source
