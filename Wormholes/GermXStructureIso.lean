module

public import Wormholes.GermXStructure
public import Wormholes.GermRegionSmooth

/-!
# Smooth representatives of isomorphisms with 𝓧-structures

A smooth invertible germ lifting a region isomorphism carries the source
𝓧-structure in both directions once its forward map does. On a nonempty region
every isomorphism arises this way, with representative unique as a germ.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.StructuredRegion

open Filter CategoryTheory
open scoped Topology

universe v u w

variable {D : Type v} {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace} {X : D → Type u}
  [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ModelSpace (X i)]
  {sheaves : StructureSheaves.{v,u,w} X} {action : Action (Rule.smooth smoothModel X) sheaves}
    {A B : StructuredRegion action}

def ofSmooth (p : Map A.region.carrier B.region.carrier) (hp : Map.Smooth smoothModel smoothModel p)
    (h : action.pull (Region.ofSmooth (A := A.region) (B := B.region) p hp).hom B.xStructure = A.xStructure) :
    A ≅ B :=
  iso (Region.ofSmooth p hp) h

theorem smooth_present_iso (i : A ≅ B) (hne : A.region.carrier.Nonempty) :
    ∃ p : Map A.region.carrier B.region.carrier, ∃ hp : Map.Smooth smoothModel smoothModel p,
      ∃ h : action.pull (Region.ofSmooth (A := A.region) (B := B.region) p hp).hom B.xStructure = A.xStructure,
        ofSmooth p hp h = i := by
  obtain ⟨p,hp,he,_⟩ := Region.smooth_present_iso ((forget action).mapIso i) hne
  change (Region.ofSmooth (A := A.region) (B := B.region) p hp).hom = i.hom.val at he
  exact ⟨p,hp,by rw [he]; exact i.hom.property,Iso.ext (hom_ext he)⟩

theorem ofSmooth_eq_iff {p q : Map A.region.carrier B.region.carrier}
    (hp : Map.Smooth smoothModel smoothModel p) (hq : Map.Smooth smoothModel smoothModel q)
    (h : action.pull (Region.ofSmooth (A := A.region) (B := B.region) p hp).hom B.xStructure = A.xStructure)
    (k : action.pull (Region.ofSmooth (A := A.region) (B := B.region) q hq).hom B.xStructure = A.xStructure) :
    ofSmooth p hp h = ofSmooth q hq k ↔ p.EquivOn q := by
  constructor
  · intro he x hx
    have he' := congrArg (fun i : A ≅ B => i.hom.val) he
    change Region.mk (Region.Rep.ofMap _ p.maps hp.forward) =
      Region.mk (Region.Rep.ofMap _ q.maps hq.forward) at he'
    filter_upwards [Region.mk_eq.mp he' x hx] with y hy
    exact Option.some.inj hy
  · intro he
    apply Iso.ext
    apply hom_ext
    change Region.mk (Region.Rep.ofMap _ p.maps hp.forward) =
      Region.mk (Region.Rep.ofMap _ q.maps hq.forward)
    apply Region.mk_eq.mpr
    intro x hx
    filter_upwards [he x hx] with y hy
    exact congrArg some hy

end Wormholes.Spatial.Germ.StructuredRegion
