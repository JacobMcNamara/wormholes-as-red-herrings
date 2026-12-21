module

public import Wormholes.SourceGermCutRestrict
public import Wormholes.SourceBoundaryMaps

/-!
# Keeping the incoming boundary identification after a cut

The incoming edges avoid the compact piece removed by the cut.
Their restrictions therefore retain the same images and past sides.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Set Wormholes.Spatial

universe u v h v' u' z k w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {X : sources.GermRep}
  {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
    Component ⥤ Slice sources boundaryModel}
  {B : Boundary.{w} Component}

theorem cut_incomingBoundary {a : BoundaryMaps sliceFunctor B X} {K L' : Set X.ambient.base.space}
    (ha : Embedded a)
    (hs : ∀ i, OmitsSide (S := (boundaryComponents sliceFunctor B i).germRep) (X := X) (a i)
      (boundaryComponents sliceFunctor B i).sides.past)
    (hk : K ⊆ X.carrier) (hu : X.carrier ⊆ K ∪ L') (hl : IsCompact L')
    (hd : Disjoint (boundaryImage a) L') :
    ∃ c : BoundaryMaps sliceFunctor B (onSet X.ambient K), Embedded c ∧
      (∀ i, OmitsSide (S := (boundaryComponents sliceFunctor B i).germRep) (X := onSet X.ambient K)
        (c i) (boundaryComponents sliceFunctor B i).sides.past) ∧
      boundaryImage c = boundaryImage a ∧ ∀ i, c i ≫ sub X.ambient hk = a i := by
  have avoid (i : B.Index) : Disjoint (spatialImage (S := (boundaryComponents sliceFunctor B i).germRep)
      (X := X) (a i)) L' := hd.mono_left (boundaryImage_mem a i)
  have inside (i : B.Index) : spatialImage (S := (boundaryComponents sliceFunctor B i).germRep) (X := X)
    (a i) ⊆ K := by
    rintro _ ⟨x,rfl⟩
    exact (hu (point (a i) x).property).resolve_right (disjoint_left.mp (avoid i) ⟨x,rfl⟩)
  let q (i : B.Index) := restrict_target (a i) hk (inside i)
  let c : BoundaryMaps sliceFunctor B (onSet X.ambient K) := fun i => (q i).choose
  have e (i : B.Index) : c i ≫ sub X.ambient hk = a i := (q i).choose_spec.1
  have im (i : B.Index) : spatialImage (c i) = spatialImage (a i) :=
    spatialImage_of_sub hk (e i)
  refine ⟨c,⟨fun i => injective_factor (e i) (ha.inj i),?_⟩,
    fun i => (hs i).restrict_target hk (e i) hu hl (avoid i),iUnion_congr im,e⟩
  intro i j hij
  rw [im i,im j]
  exact ha.disjoint hij

end Wormholes.Source.SmoothStack.GermRep.Bordism
