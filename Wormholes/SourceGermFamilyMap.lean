module

public import Wormholes.SourceGermFamilyBase
public import Wormholes.SourceGermSplit

/-!
# Maps of germs along a finite disjoint union of spatial slices
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germOf" => Functor.obj (germs sources)

open Set

theorem disjoint_points {f : germOf S ⟶ germOf T} {g : germOf X ⟶ germOf T} :
    Disjoint (spatialImage f) (spatialImage g) ↔
      Disjoint (range (point f)) (range (point g)) := by
  constructor
  · intro h
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    exact disjoint_left.mp h ⟨x,rfl⟩ ⟨y,congrArg Subtype.val e⟩
  · intro h
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    exact disjoint_left.mp h ⟨x,rfl⟩ ⟨y,Subtype.ext e⟩

theorem spatialImage_pre_iso (e : germOf S ≅ germOf X) (a : germOf X ⟶ germOf Y) :
    spatialImage (e.hom ≫ a) = spatialImage a := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨point e.hom x,by dsimp only; rw [point_comp]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨point e.inv x,by dsimp only; rw [point_comp,← point_comp e.inv e.hom,e.inv_hom_id,point_id]⟩

theorem disjoint_post {f : germOf S ⟶ germOf Y} {g : germOf X ⟶ germOf Y} {i : germOf Y ⟶ germOf T}
    (hi : Function.Injective (point i)) (h : Disjoint (spatialImage f) (spatialImage g)) :
    Disjoint (spatialImage (f ≫ i)) (spatialImage (g ≫ i)) := by
  rw [disjoint_points] at h ⊢
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  rw [point_comp,point_comp] at e
  exact disjoint_left.mp h ⟨x,rfl⟩ ⟨y,hi e⟩

namespace BoundaryUnion
universe w
variable {ι : Type w} {D : ι → CoorientedGermRep sources} (boundaryUnion : BoundaryUnion D)
    (a : ∀ i : ι, (germs sources).obj (D i).germRep ⟶ (germs sources).obj X)

theorem point_leg_desc (i : ι) (x : (D i).germRep.carrier) :
    point (boundaryUnion.desc a) (point (boundaryUnion.leg i) x) = point (a i) x := by
  rw [← point_comp,boundaryUnion.leg_desc]

theorem image_desc : spatialImage (boundaryUnion.desc a) = ⋃ i, spatialImage (a i) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨i,y,rfl⟩ := boundaryUnion.cover x
    exact mem_iUnion.mpr ⟨i,y,(congrArg Subtype.val (boundaryUnion.point_leg_desc a i y)).symm⟩
  · intro hz
    obtain ⟨i,y,rfl⟩ := mem_iUnion.mp hz
    exact ⟨_,congrArg Subtype.val (boundaryUnion.point_leg_desc a i y)⟩

theorem injective_desc (hi : ∀ i, Function.Injective (point (a i)))
    (hd : Pairwise fun i j => Disjoint (spatialImage (a i)) (spatialImage (a j))) :
    Function.Injective (point (boundaryUnion.desc a)) := by
  intro x y he
  obtain ⟨i,s,rfl⟩ := boundaryUnion.cover x
  obtain ⟨j,t,rfl⟩ := boundaryUnion.cover y
  rw [boundaryUnion.point_leg_desc,boundaryUnion.point_leg_desc] at he
  by_cases h : i = j
  · subst j
    rw [hi i he]
  · exact (disjoint_left.mp (disjoint_points.mp (hd h)) ⟨s,he⟩ ⟨t,rfl⟩).elim

theorem future_desc (h : ∀ i, OmitsSide (a i) (D i).sides.future) :
    OmitsSide (boundaryUnion.desc a) boundaryUnion.apex.sides.future :=
  (boundaryUnion.future _).mpr fun i => by rw [boundaryUnion.leg_desc]; exact h i

theorem past_desc (h : ∀ i, OmitsSide (a i) (D i).sides.past) :
    OmitsSide (boundaryUnion.desc a) boundaryUnion.apex.sides.past :=
  (boundaryUnion.past _).mpr fun i => by rw [boundaryUnion.leg_desc]; exact h i

end BoundaryUnion

end Wormholes.Source.SmoothStack.GermRep
