module

public import Wormholes.SourceBoundaryMaps
public import Wormholes.SourceBoundaryPair
public import Wormholes.SourceGermSumPoints
public import Wormholes.SourceGermRemainingBoundarySides

/-!
# Outgoing boundary identifications for a disjoint union of regions
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial Outward Outward.ComponentMaps Set

universe u v h v' u' z k w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {S X Y T : sources.GermRep}
  {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
    Component ⥤ Slice sources boundaryModel}
  {B D : Boundary.{w} Component}

local notation "germOf" => Functor.obj (germs sources)
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

private theorem fills_empty (p : germOf (emptyGermRep sources) ⟶ germOf X) (q : germOf (emptyGermRep sources) ⟶
    germOf Y) :
    Fills p q := by
  obtain ⟨_,s,hs,f,g,hf,hg⟩ := simultaneous_representative p q
  exact Fills.of_eventually s hs f g hf hg (fun _ hz => (s.valid hz).elim)

private theorem posted_remaining {a : BoundaryMaps sliceFunctor B X} (ha : OutgoingBoundary a)
    (p : germOf (emptyGermRep sources) ⟶ germOf X) (i : germOf X ⟶ germOf T) :
    boundaryImage (sliceFunctor := sliceFunctor) (B := B) (X := T) (post (componentGerm) a i) =
      remaining p i := by
  ext t
  constructor
  · intro ht
    obtain ⟨j,y,hy⟩ := mem_iUnion.mp ht
    have hf : (point (X := (boundaryComponents sliceFunctor B j).germRep) (a j) y).val ∈ frontier X.carrier := by
      rw [ha.boundary]
      exact boundaryImage_mem a j ⟨y,rfl⟩
    refine ⟨_,hf,?_,?_⟩
    · rintro ⟨x,_⟩
      exact x.property.elim
    · rw [← point_comp]
      exact hy
  · rintro ⟨x,hx,_,rfl⟩
    rw [ha.boundary] at hx
    obtain ⟨j,y,hy⟩ := mem_iUnion.mp hx
    have he : point (X := (boundaryComponents sliceFunctor B j).germRep) (a j) y = x := Subtype.ext hy
    refine mem_iUnion.mpr ⟨j,y,?_⟩
    change (point (X := (boundaryComponents sliceFunctor B j).germRep) (a j ≫ i) y).val = _
    rw [point_comp,he]

private theorem post_avoids {i : germOf X ⟶ germOf T} {j : germOf Y ⟶ germOf T}
    (hd : Disjoint (range (point i)) (range (point j))) (f : germOf S ⟶ germOf X) :
    Disjoint (spatialImage (f ≫ i)) (spatialImage j) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  change (point j y).val = (point (f ≫ i) x).val at hy
  rw [point_comp] at hy
  exact disjoint_left.mp hd ⟨point f x,rfl⟩ ⟨y,Subtype.ext hy⟩

theorem OutgoingBoundary.sum {a : BoundaryMaps sliceFunctor B X} {b : BoundaryMaps sliceFunctor D Y}
    (ha : OutgoingBoundary a) (hb : OutgoingBoundary b) :
    OutgoingBoundary (sliceFunctor := sliceFunctor) (X := GermRep.sum X Y) (B := B.sum D)
      (ComponentMaps.join (componentGerm) (post (componentGerm) a (germSumCone ha.compact hb.compact).leftMap)
        (post (componentGerm) b (germSumCone ha.compact hb.compact).rightMap)) := by
  let Z := GermRep.sum X Y
  let i : germOf X ⟶ germOf Z := (germSumCone ha.compact hb.compact).leftMap
  let j : germOf Y ⟶ germOf Z := (germSumCone ha.compact hb.compact).rightMap
  let p := (germs sources).map (emptyHom X)
  let q := (germs sources).map (emptyHom Y)
  have ht : IsCompact Z.carrier := sum_compact ha.compact hb.compact
  have h : GluedRegions p q i j := gluedRegions_empty p q rfl ha.compact hb.compact
  have hd : Disjoint (range (point i)) (range (point j)) :=
    germSumCone_disjoint ha.compact hb.compact
  obtain ⟨hfront,hdis⟩ := h.frontier_eq ha.compact hb.compact ht (fills_empty p q)
  let ai : BoundaryMaps sliceFunctor B Z := post (componentGerm) a i
  let bj : BoundaryMaps sliceFunctor D Z := post (componentGerm) b j
  have hf : boundaryImage ai = remaining p i := posted_remaining ha p i
  have hg : boundaryImage bj = remaining q j := posted_remaining hb q j
  refine ⟨ht,(embedded_join ai bj).mpr ⟨ha.embedded.post h.left,hb.embedded.post h.right,?_⟩,
    ?_,?_⟩
  · rw [hf,hg]
    exact hdis
  · rintro (x | y)
    · exact (ha.sides x).post ha.compact hb.compact h.left h.cover
        (post_avoids hd (a x))
    · exact (hb.sides y).post hb.compact ha.compact h.right (fun z => (h.cover z).symm)
        (post_avoids hd.symm (b y))
  · exact hfront.trans ((congrArg₂ (· ∪ ·) hf.symm hg.symm).trans (boundaryImage_join ai bj).symm)

end Wormholes.Source.SmoothStack.GermRep.Bordism
