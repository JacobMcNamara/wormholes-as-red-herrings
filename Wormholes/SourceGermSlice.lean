module

public import Wormholes.SourceGermFamilyBase
public import Wormholes.GermGluingBoundaryCharts
public import Wormholes.SourceGermCarries
public import Wormholes.SourceGermPoints

/-!
# A connected spatial manifold B (§3.1)

B carries a germ of spacetime, including its 𝓧-structure, and an
arrow of time. Lean records the coorientation by the past and future
sides near B. The two half-space conditions make B a hypersurface.

An 𝓧-isomorphism preserves this arrow of time. No Hermitian structure
has been chosen yet. The dual B^∨ reverses the arrow of time, keeping
the same ambient 𝓧-structure. On isomorphisms `reverseArrowOfTime` uses the covariant
map u ↦ (u^∨)⁻¹ associated to (3.9).
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory
open Wormholes.Spatial.Germ (BoundaryModelAt)

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {boundaryModel : Set ModelSpace}

structure Slice (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) (boundaryModel :
    Set ModelSpace) extends CoorientedGermRep sources where
  connected : IsConnected germRep.carrier
  futureModel : ∀ x ∈ germRep.carrier, BoundaryModelAt smoothModel boundaryModel sides.futureᶜ x
  pastModel : ∀ x ∈ germRep.carrier, BoundaryModelAt smoothModel boundaryModel sides.pastᶜ x

namespace Slice

/-- An 𝓧-isomorphism of germs of spacetime carrying the past to the
past and the future to the future. The sides are compared as germs. -/
structure XIso (s t : Slice sources boundaryModel) where
  iso : (germs sources).obj s.germRep ≅ (germs sources).obj t.germRep
  future : CarriesSide iso.hom s.sides.future t.sides.future
  past : CarriesSide iso.hom s.sides.past t.sides.past

variable {s t r : Slice sources boundaryModel}

theorem XIso.ext {f g : XIso s t} (h : f.iso.hom = g.iso.hom) : f = g := by
  have e : f.iso = g.iso := Iso.ext h
  cases f
  cases g
  congr

def XIso.refl (s : Slice sources boundaryModel) : XIso s s :=
  ⟨Iso.refl _, CarriesSide.id _, CarriesSide.id _⟩

def XIso.trans (f : XIso s t) (g : XIso t r) : XIso s r :=
  ⟨f.iso ≪≫ g.iso, f.future.comp g.future, f.past.comp g.past⟩

def XIso.symm (f : XIso s t) : XIso t s :=
  ⟨f.iso.symm, f.future.symm, f.past.symm⟩

instance groupoid (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) (boundaryModel :
    Set ModelSpace) : Groupoid (Slice sources boundaryModel) where
  Hom := XIso
  id := XIso.refl
  comp := XIso.trans
  inv := XIso.symm
  id_comp f := XIso.ext (Category.id_comp f.iso.hom)
  comp_id f := XIso.ext (Category.comp_id f.iso.hom)
  assoc f g k := XIso.ext (Category.assoc f.iso.hom g.iso.hom k.iso.hom)
  comp_inv f := XIso.ext f.iso.hom_inv_id
  inv_comp f := XIso.ext f.iso.inv_hom_id

def forget (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) (boundaryModel : Set ModelSpace) :
    Slice sources boundaryModel ⥤ (shrink sources).Localization where
  obj s := (germs sources).obj s.germRep
  map f := f.iso.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance forget_faithful : (forget sources boundaryModel).Faithful where
  map_injective := fun h => XIso.ext h

theorem carries_future (f : s ⟶ t) :
    CarriesSide ((forget sources boundaryModel).map f) s.sides.future t.sides.future := f.future

theorem carries_past (f : s ⟶ t) :
    CarriesSide ((forget sources boundaryModel).map f) s.sides.past t.sides.past := f.past

def reverse (s : Slice sources boundaryModel) : Slice sources boundaryModel :=
  ⟨s.toCoorientedGermRep.reverse,s.connected,s.pastModel,s.futureModel⟩

@[simp] theorem reverse_reverse (s : Slice sources boundaryModel) : s.reverse.reverse = s := rfl

def reverseArrowOfTime (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) (boundaryModel :
    Set ModelSpace) : Slice sources boundaryModel ⥤ Slice sources boundaryModel where
  obj := reverse
  map f := ⟨f.iso,f.past,f.future⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem reverseArrowOfTime_sq (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) (boundaryModel :
    Set ModelSpace) :
    reverseArrowOfTime sources boundaryModel ⋙ reverseArrowOfTime sources boundaryModel = 𝟭 _ := rfl

theorem reverseArrowOfTime_forget (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel)
    (boundaryModel : Set ModelSpace) :
    reverseArrowOfTime sources boundaryModel ⋙ forget sources boundaryModel = forget sources boundaryModel := rfl

end Slice

end Wormholes.Source.SmoothStack.GermRep
