module

public import Wormholes.SourceSelfGluingRelation
public import Wormholes.GluingByPairs

/-!
# Boundary identifications before gluing

Write the boundary as B ⊔ (D ⊔ D^∨), with all components
outgoing as in (3.10). Of the two copies of D one was incoming,
so we reverse its arrow of time. Glue these two copies together.
The boundary identifications on B give those of the result.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {S X Y T W Z : sources.GermRep}

open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R U V : Boundary.{w} Component}
  {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
    (sliceFunctor ⋙ Slice.forget sources boundaryModel)}

local notation "germOf" => Functor.obj (germs sources)

local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

open GluingDiagram

abbrev combine (a : BoundaryMaps sliceFunctor B X) (b : BoundaryMaps sliceFunctor D X) :
    BoundaryMaps sliceFunctor (B.sum D) X :=
  ComponentMaps.join (componentGerm) a b

/-- Use the identification of the underlying germs after reversing the arrow of time on each incoming component. -/
abbrev incomingAsOutgoing (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm))
    (a : BoundaryMaps sliceFunctor B X) :
    BoundaryMaps sliceFunctor (hermitianData.dual B) X := forgetArrow.incoming (A := B) a

/-- The outgoing boundary maps on B ⊔ (D ⊔ D^∨) before gluing the two copies of D. -/
abbrev mapsBeforeGluing (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm))
    (a : BoundaryMaps sliceFunctor B X) (b c : BoundaryMaps sliceFunctor D X) :
    BoundaryMaps sliceFunctor (BoundaryBeforeGluing hermitianData B D) X := combine a (combine b
      (incomingAsOutgoing forgetArrow c))

theorem pull_associate (a : BoundaryMaps sliceFunctor B X) (b : BoundaryMaps sliceFunctor D X)
    (c : BoundaryMaps sliceFunctor R X) :
    ComponentMaps.pull (componentGerm) (Boundary.assoc B D R) (combine a (combine b c)) =
      combine (combine a b) c := by
  funext i
  rcases i with ((i | i) | i)
  · change (componentGerm).map (𝟙 _) ≫ a i = a i
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  · change (componentGerm).map (𝟙 _) ≫ b i = b i
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  · change (componentGerm).map (𝟙 _) ≫ c i = c i
    erw [CategoryTheory.Functor.map_id, Category.id_comp]

variable {a : BoundaryMaps sliceFunctor B X} {b c : BoundaryMaps sliceFunctor D X}

theorem mapsBeforeGluing_boundaryIdentifications (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
    (h : OutgoingBoundary (mapsBeforeGluing forgetArrow a b c)) :
    BoundaryIdentifications c (combine a b) := by
  apply (outgoing_iff o).mp
  have k := h.relabel (Boundary.assoc B D (hermitianData.dual D))
  erw [pull_associate] at k
  exact k

theorem mapsBeforeGluing_post (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm))
    (a : BoundaryMaps sliceFunctor B X) (b c : BoundaryMaps sliceFunctor D X)
    (m : germOf X ⟶ germOf T) :
    post (componentGerm) (mapsBeforeGluing forgetArrow a b c) m = mapsBeforeGluing forgetArrow (along a m)
      (along b m) (along c m) := by
  unfold mapsBeforeGluing combine incomingAsOutgoing along
  erw [post_join,post_join,forgetArrow.post_incoming]
  rfl

theorem mapsBeforeGluing_eq {a' : BoundaryMaps sliceFunctor B X} {b' c' : BoundaryMaps sliceFunctor D X} :
    mapsBeforeGluing forgetArrow a b c = mapsBeforeGluing forgetArrow a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  unfold mapsBeforeGluing combine incomingAsOutgoing
  erw [join_eq,join_eq,forgetArrow.incoming_inj.eq_iff]
  rfl

theorem mapsBeforeGluing_cases (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm))
    (x : BoundaryMaps sliceFunctor (BoundaryBeforeGluing hermitianData B D) X) :
    ∃ (a : BoundaryMaps sliceFunctor B X) (b c : BoundaryMaps sliceFunctor D X), x =
      mapsBeforeGluing forgetArrow a b c := by
  let y := right (componentGerm) (A := B) (B := D.sum (hermitianData.dual D)) x
  let z := right (componentGerm) (A := D) (B := hermitianData.dual D) y
  refine ⟨left (componentGerm) x,left (componentGerm) y,forgetArrow.outgoing z,?_⟩
  unfold mapsBeforeGluing combine incomingAsOutgoing
  rw [forgetArrow.in_out]
  unfold z
  rw [join_split]
  exact (join_split (componentGerm) x).symm

/-- The images of the three disjoint families of components in the frontier are pairwise disjoint. -/
theorem mapsBeforeGluing_separation (h : BoundaryIdentifications c (combine a b)) :
    Embedded a ∧ Embedded b ∧ Disjoint (boundaryImage a) (boundaryImage b) ∧
      Disjoint (boundaryImage a) (boundaryImage c) ∧ Disjoint (boundaryImage b) (boundaryImage c) := by
  obtain ⟨ha,hb,hab⟩ := (embedded_join a b).mp h.outgoingEmbedded
  have hs := h.separate.symm
  unfold combine at hs
  rw [boundaryImage_join,disjoint_union_left] at hs
  exact ⟨ha,hb,hab,hs⟩

theorem exists_gluingOfPairs [LocallyCompactSpace ModelSpace] (h : BoundaryIdentifications c (combine a b)) :
    ∃ (T : sources.GermRep) (m : germOf X ⟶ germOf T), GluesBoundaryPairs b c m ∧ IsCompact T.carrier := by
  obtain ⟨_,hb,_,_,d⟩ := mapsBeforeGluing_separation h
  let q := family (boundaryComponents sliceFunctor D)
  obtain ⟨k,_⟩ := opposite_sides q.apex.sides
    (q.future_desc b fun i => h.outgoing (.inr i)) (q.past_desc c h.incoming)
  have eb : spatialImage (q.desc b) = boundaryImage b := q.image_desc b
  have ec : spatialImage (q.desc c) = boundaryImage c := q.image_desc c
  obtain ⟨T,ht,m,p⟩ := k.hasSelfGluing q.apex.compact h.compact
    (q.injective_desc b hb.inj hb.disjoint)
    (q.injective_desc c h.incomingEmbedded.inj h.incomingEmbedded.disjoint)
    (disjoint_points.mp (by rw [eb,ec]; exact d))
  exact ⟨T,m,(gluesBoundaryPairs_iff q).mpr p,ht⟩

/-- The unglued components give the entire outgoing boundary after gluing, with their induced 𝓧-structures. -/
theorem GluesBoundaryPairs.outgoing {m : germOf X ⟶ germOf T} (h : GluesBoundaryPairs b c m)
    (k : BoundaryIdentifications c (combine a b)) (ht : IsCompact T.carrier) : OutgoingBoundary (along a m) := by
  obtain ⟨ha,hb,dab,dac,dbc⟩ := mapsBeforeGluing_separation k
  let q := family (boundaryComponents sliceFunctor D)
  have eb : spatialImage (q.desc b) = boundaryImage b := q.image_desc b
  have ec : spatialImage (q.desc c) = boundaryImage c := q.image_desc c
  have hm := (gluesBoundaryPairs_iff q).mp h
  have fill := (opposite_sides q.apex.sides
    (q.future_desc b fun i => k.outgoing (.inr i)) (q.past_desc c k.incoming)).2
  have keep (i : B.Index) := hm.exterior q.apex.compact k.compact
    (q.injective_desc b hb.inj hb.disjoint)
    (disjoint_points.mp (by rw [eb,ec]; exact dbc))
    (a := a i) (boundaryComponents sliceFunctor B i).compact
    (by rw [eb]; exact dab.mono_left (boundaryImage_mem a i))
    (by rw [ec]; exact dac.mono_left (boundaryImage_mem a i))
  refine ⟨ht,h.embedded ha dab dac,fun i => (keep i).1 _ (k.outgoing (.inl i)),?_⟩
  have eq := k.boundary
  unfold combine at eq
  rw [boundaryImage_join] at eq
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,hb,hc,hz⟩ := hm.frontier_preimage fill ht hz
    rw [eq] at hx
    rw [eb] at hb
    rw [ec] at hc
    exact (boundaryImage_along _ _ _).mpr ⟨x,(hx.resolve_left hc).resolve_right hb,hz⟩
  · intro hz
    obtain ⟨i,x,rfl⟩ := mem_iUnion.mp hz
    apply (keep i).2 x
    rw [eq]
    exact Or.inr (Or.inl (boundaryImage_mem a i ⟨x,rfl⟩))

end Wormholes.Source.SmoothStack.GermRep.Bordism
