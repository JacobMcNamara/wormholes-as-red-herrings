module

public import Wormholes.SourceGermSlice
public import Wormholes.SourceGermBarSides
public import Wormholes.SourceGermBarPoints

/-!
# Conjugation on connected spatial manifolds

Conjugation of the 𝓧-structure leaves the smooth manifold unchanged.
Keep the past and future sides in their original order. The
half-space conditions remain valid, and reversing the arrow of time
commutes with conjugation.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.Conjugation

open CategoryTheory GermRep
open Wormholes.Spatial.Germ (BoundaryModelAt Spacetime Sides)

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} (conjugation : sources.Conjugation)
    {boundaryModel : Set ModelSpace}

def barSides (X : sources.GermRep) (s : Sides X.carrier) : Sides (conjugation.barGermRep.obj X).carrier where
  future := conjugation.barSet X s.future
  past := conjugation.barSet X s.past
  open_future := s.open_future.preimage (conjugation.baseHomeo X).continuous
  open_past := s.open_past.preimage (conjugation.baseHomeo X).continuous
  accum_future := by
    change (conjugation.baseHomeo X) ⁻¹' X.carrier ⊆ closure ((conjugation.baseHomeo X) ⁻¹' s.future)
    rw [← Homeomorph.preimage_closure]
    exact Set.preimage_mono s.accum_future
  accum_past := by
    change (conjugation.baseHomeo X) ⁻¹' X.carrier ⊆ closure ((conjugation.baseHomeo X) ⁻¹' s.past)
    rw [← Homeomorph.preimage_closure]
    exact Set.preimage_mono s.accum_past
  local_sides x hx :=
    ((conjugation.baseHomeo X).continuous.tendsto x).eventually (s.local_sides (conjugation.baseHomeo X x) hx)

theorem boundary_preimage_eqToHom {X Y : Spacetime.{u} smoothModel} (e : X = Y)
    {s r : Set Y.space} (h : ∀ x ∈ s, BoundaryModelAt smoothModel boundaryModel r x) :
    ∀ x ∈ (eqToHom e).toFun ⁻¹' s, BoundaryModelAt smoothModel boundaryModel ((eqToHom e).toFun ⁻¹' r) x := by
  subst e
  exact h

def barSlice (s : Slice sources boundaryModel) : Slice sources boundaryModel where
  germRep := conjugation.barGermRep.obj s.germRep
  compact := (conjugation.baseHomeo s.germRep).isCompact_preimage.mpr s.compact
  sides := conjugation.barSides s.germRep s.sides
  connected := (conjugation.baseHomeo s.germRep).isConnected_preimage.mpr s.connected
  futureModel := boundary_preimage_eqToHom (conjugation.base s.germRep.ambient) s.futureModel
  pastModel := boundary_preimage_eqToHom (conjugation.base s.germRep.ambient) s.pastModel

def sliceBar (boundaryModel : Set ModelSpace) : Slice sources boundaryModel ⥤ Slice sources boundaryModel where
  obj := conjugation.barSlice
  map f := ⟨conjugation.germBar.mapIso f.iso, conjugation.carriesSide f.future, conjugation.carriesSide f.past⟩
  map_id _ := Slice.XIso.ext (conjugation.germBar.map_id _)
  map_comp f g := Slice.XIso.ext (conjugation.germBar.map_comp f.iso.hom g.iso.hom)

theorem sliceBar_forget (boundaryModel : Set ModelSpace) :
    conjugation.sliceBar boundaryModel ⋙ Slice.forget sources boundaryModel =
      Slice.forget sources boundaryModel ⋙ conjugation.germBar := rfl

theorem sliceBar_reverseArrowOfTime (boundaryModel : Set ModelSpace) :
    conjugation.sliceBar boundaryModel ⋙ Slice.reverseArrowOfTime sources boundaryModel =
      Slice.reverseArrowOfTime sources boundaryModel ⋙ conjugation.sliceBar boundaryModel := rfl

private theorem slice_ext {s t : Slice sources boundaryModel} (e : s.germRep = t.germRep)
    (hf : s.sides.future =
      (eqToHom (congrArg (fun X : sources.GermRep => X.ambient.base) e)).toFun ⁻¹' t.sides.future)
    (hp : s.sides.past =
      (eqToHom (congrArg (fun X : sources.GermRep => X.ambient.base) e)).toFun ⁻¹' t.sides.past) :
    s = t := by
  rcases s with ⟨⟨X,_,⟨f,p,_⟩⟩,_⟩
  rcases t with ⟨⟨Y,_,⟨g,q,_⟩⟩,_⟩
  change X = Y at e
  subst X
  change f = g at hf
  change p = q at hp
  subst f p
  rfl

theorem sliceBar_obj_square (s : Slice sources boundaryModel) :
    (conjugation.sliceBar boundaryModel).obj ((conjugation.sliceBar boundaryModel).obj s) = s :=
  slice_ext (conjugation.barGermRep_obj_square s.germRep)
    (conjugation.barSet_twice s.germRep s.sides.future) (conjugation.barSet_twice s.germRep s.sides.past)

theorem sliceBar_square (boundaryModel : Set ModelSpace) :
    conjugation.sliceBar boundaryModel ⋙ conjugation.sliceBar boundaryModel = 𝟭 _ := by
  refine CategoryTheory.Functor.ext conjugation.sliceBar_obj_square ?_
  intro s t f
  apply (Slice.forget sources boundaryModel).map_injective
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom conjugation.germBar_square f.iso.hom

end Wormholes.Source.SmoothStack.Conjugation
