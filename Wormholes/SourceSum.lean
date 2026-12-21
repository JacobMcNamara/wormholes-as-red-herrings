module

public import Wormholes.SourceSiteSum
public import Wormholes.SourceStackDescent
public import Wormholes.SourceBinaryPushout
public import Wormholes.SpatialGluingAndUnion

/-!
# Disjoint union of 𝓧-manifolds for a stack in groupoids

The two restrictions to the empty overlap receive the unique maps
from a common empty 𝓧-manifold. Descent produces the 𝓧-structure on the
disjoint union. Since the empty 𝓧-manifold is initial, this pushout
is a coproduct.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory Opposite
open Wormholes.Spatial.Germ

universe v u v' u' h
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {F : Pseudofunctor (LocallyDiscrete (Spacetime.{u} smoothModel)ᵒᵖ) Cat.{v', u'}}
  [FullDescent F (Spacetime.site smoothModel)] [∀ Y : Spacetime.{u} smoothModel, IsGroupoid (F.obj (.mk (op Y)))]
  (X Y : F.CoGrothendieck)

def sumCone : Outward.UnionCone X Y := by
  let A := X.base
  let B := Y.base
  let f := Spacetime.sumIncl A B
  let p := (emptyInitial smoothModel).to A
  let q := (emptyInitial smoothModel).to B
  let x : ∀ i, F.obj (.mk (op (Spacetime.sumFamily A B i))) := fun i =>
    Bool.rec X.fiber Y.fiber i
  let w := (FullDescent.emptyTotal F).fiber
  let b := (FullDescent.emptyFiberHomUnique F w ((F.map p.op.toLoc).toFunctor.obj X.fiber)).default
  let c := (FullDescent.emptyFiberHomUnique F w ((F.map q.op.toLoc).toFunctor.obj Y.fiber)).default
  let h := FullDescent.glued_disjoint (F := F) (f := f) (Spacetime.sum_pullback A B)
    (Spacetime.sum_cover A B) x w b c (empty_cover smoothModel) (Spacetime.sum_pushout A B)
  let z := h.choose
  let t := h.choose_spec.choose
  have po := h.choose_spec.choose_spec
  refine ⟨⟨Spacetime.sum A B, z⟩, Binary.leg (f false) (t false), Binary.leg (f true) (t true), ?_⟩
  intro T l r
  obtain ⟨a, hl, hr⟩ := po.exists_desc l r ((FullDescent.emptyTotalInitial F).hom_ext _ _)
  exact ⟨a, ⟨hl, hr⟩, fun _ e => po.hom_ext (e.1.trans hl.symm) (e.2.trans hr.symm)⟩

theorem sumCone_base : (sumCone X Y).apex.base = Spacetime.sum X.base Y.base := rfl

theorem sumCone_left : (sumCone X Y).leftMap.base = Spacetime.inl X.base Y.base := rfl

theorem sumCone_right : (sumCone X Y).rightMap.base = Spacetime.inr X.base Y.base := rfl

theorem sumCone_cover (z : (sumCone X Y).apex.base.space) :
    (∃ x : X.base.space, (sumCone X Y).leftMap.base x = z) ∨
      (∃ y : Y.base.space, (sumCone X Y).rightMap.base y = z) := by
  change X.base.space ⊕ Y.base.space at z
  rcases z with x | y
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

end Wormholes.Source
