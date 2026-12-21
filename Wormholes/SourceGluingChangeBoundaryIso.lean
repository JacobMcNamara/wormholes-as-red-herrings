module

public import Wormholes.SourceGluePair

/-!
# Changing the identifications on a pair of boundaries to be glued

Changing both parametrizations by the same 𝓧-isomorphism of germs
leaves the gluing unchanged. So does interchanging the components
and reversing both arrows of time. After forgetting the arrows of
time this is the common isomorphism `forgetArrow.underlyingIso`.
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
local notation "regions" => outgoingRegions sliceFunctor

open GluingDiagram

abbrev reindexEdges (f : R ⟶ B) (a : BoundaryMaps sliceFunctor B X) : BoundaryMaps sliceFunctor R X :=
    ComponentMaps.pull (componentGerm) f a

theorem Displays.pull {x : OutgoingIsoClass (regions).restriction B} {a : BoundaryMaps sliceFunctor R X}
    {f : B ⟶ R}
    (h : Displays (relabelBoundary f x) a) : Displays x (reindexEdges f a) := by
  have k := h.relabelBoundary (inv f) (reindexEdges f a) (by
    unfold reindexEdges
    erw [← pull_comp,IsIso.inv_hom_id,pull_id])
  rw [relabelBoundary_comp,IsIso.hom_inv_id,relabelBoundary_id] at k
  exact k

variable {a : BoundaryMaps sliceFunctor B X} {b c : BoundaryMaps sliceFunctor D X}
  {m : (germs sources).obj X ⟶ (germs sources).obj T}

theorem GluesBoundaryPairs.change (h : GluesBoundaryPairs b c m) (σ : R.Index ≃ D.Index)
    (φ : ∀ i, germOf (boundaryComponents sliceFunctor R i).germRep ≅ germOf (boundaryComponents sliceFunctor D
      (σ i)).germRep) :
    GluesBoundaryPairs (sliceFunctor := sliceFunctor) (D := R) (fun i => (φ i).hom ≫ b (σ i))
      (fun i => (φ i).hom ≫ c (σ i)) m := by
  constructor
  · funext i
    have hi : b (σ i) ≫ m = c (σ i) ≫ m := congrFun h.agree (σ i)
    change ((φ i).hom ≫ b (σ i)) ≫ m = ((φ i).hom ≫ c (σ i)) ≫ m
    rw [Category.assoc,Category.assoc,hi]
  · exact h.onto
  · have lift {x y} (e : IdentifiedBoundaryPoints b c x y) :
        IdentifiedBoundaryPoints (sliceFunctor := sliceFunctor) (D := R) (X := X) (fun i => (φ i).hom ≫ b (σ i))
          (fun i => (φ i).hom ≫ c (σ i)) x y := by
      obtain ⟨j,z,rfl,rfl⟩ := e
      obtain ⟨i,rfl⟩ := σ.surjective j
      obtain ⟨w,rfl⟩ := (homeomorph (φ i)).surjective z
      exact ⟨i,w,point_comp _ _ _,point_comp _ _ _⟩
    exact fun x y e => (h.fibers x y e).imp_right (Or.imp lift lift)

theorem GluesBoundaryPairs.pull (h : GluesBoundaryPairs b c m) (g : R ⟶ D) :
    GluesBoundaryPairs (reindexEdges g b) (reindexEdges g c) m :=
  h.change (R := R) g.indexEquiv fun i => (sliceFunctor.map (g.onPiece i).hom).iso

theorem GluesBoundaryPairs.reverseArrowsOfTime (h : GluesBoundaryPairs b c m) (forgetArrow :
    ForgetArrowOfTime hermitianData (componentGerm)) :
    GluesBoundaryPairs (incomingAsOutgoing forgetArrow c) (incomingAsOutgoing forgetArrow b) m :=
  h.swap.change (R := hermitianData.dual D) (Equiv.refl _) fun i => forgetArrow.underlyingIso.app (D.piece i)

theorem mapsBeforeGluing_pull (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm)) (f : R ⟶ B)
    (g : U ⟶ D)
    (a : BoundaryMaps sliceFunctor B X) (b c : BoundaryMaps sliceFunctor D X) :
    reindexEdges (blocks hermitianData f g) (mapsBeforeGluing forgetArrow a b c) =
      mapsBeforeGluing forgetArrow (reindexEdges f a) (reindexEdges g b) (reindexEdges g c) := by
  unfold blocks mapsBeforeGluing combine reindexEdges incomingAsOutgoing
  erw [pull_pair,pull_pair,forgetArrow.incoming_natural]

theorem mapsBeforeGluing_reverse (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm))
    (a : BoundaryMaps sliceFunctor B X) (b c : BoundaryMaps sliceFunctor D X) :
    reindexEdges (flipBlock hermitianData B D) (mapsBeforeGluing forgetArrow a (incomingAsOutgoing forgetArrow
      c) (incomingAsOutgoing forgetArrow b)) =
      mapsBeforeGluing forgetArrow a b c := by
  unfold reindexEdges mapsBeforeGluing combine incomingAsOutgoing
  erw [flipBlock,pull_pair,pull_id,reverseMap,pull_comp,pull_pair,pull_id,
    forgetArrow.incoming_twice,← pull_comp,Boundary.HermitianData.eta,eqToHom_trans,
    eqToHom_refl,pull_id,pull_swap]

theorem has_mapsBeforeGluing (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm))
    (x : OutgoingIsoClass (regions).restriction (BoundaryBeforeGluing hermitianData B D)) :
    ∃ (X : sources.GermRep) (a : BoundaryMaps sliceFunctor B X) (b c : BoundaryMaps sliceFunctor D X),
      Displays x (mapsBeforeGluing forgetArrow a b c) := by
  obtain ⟨X,e,hx,-⟩ := has_outgoing x
  obtain ⟨a,b,c,rfl⟩ := mapsBeforeGluing_cases forgetArrow e
  exact ⟨X,a,b,c,hx⟩

variable [LocallyCompactSpace ModelSpace] (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
include o

theorem gluePair_natural (f : B ⟶ R) (g : D ⟶ U)
    (x : OutgoingIsoClass (regions).restriction (BoundaryBeforeGluing hermitianData B D)) :
    gluePair o R U (relabelBoundary (blocks hermitianData f g) x) = relabelBoundary f (gluePair o B D x) := by
  obtain ⟨X,a,b,c,h⟩ := has_mapsBeforeGluing forgetArrow (relabelBoundary (blocks hermitianData f g) x)
  have k := h.pull
  rw [mapsBeforeGluing_pull] at k
  obtain ⟨T,m,hm,hy⟩ := gluePair_rep o h
  apply (relabelBoundary (R := (regions).restriction) f).symm.injective
  rw [Equiv.symm_apply_apply]
  have he : Displays ((relabelBoundary f).symm (gluePair o R U (relabelBoundary (blocks hermitianData f g) x)))
      (reindexEdges f (along a m)) := by
    apply Displays.pull
    rw [Equiv.apply_symm_apply]
    exact hy
  symm
  apply gluePair_eq o k (hm.pull g)
  have eq : along (reindexEdges f a) m = reindexEdges f (along a m) := by
    funext i
    exact Category.assoc _ _ _
  rw [eq]
  exact he

theorem gluePair_reverse (B D : Boundary.{w} Component)
    (x : OutgoingIsoClass (regions).restriction (BoundaryBeforeGluing hermitianData B D)) :
    gluePair o B (hermitianData.dual D) (relabelBoundary (flipBlock hermitianData B D) x) =
      gluePair o B D x := by
  obtain ⟨X,a,b,c,h⟩ := has_mapsBeforeGluing forgetArrow x
  obtain ⟨T,m,hm,hy⟩ := gluePair_rep o h
  exact gluePair_eq o (h.relabelBoundary _ _ (mapsBeforeGluing_reverse forgetArrow a b c))
    (hm.reverseArrowsOfTime forgetArrow) hy

theorem gluePair_zero (x : OutgoingIsoClass (regions).restriction B) :
    gluePair o B (Boundary.empty Component) (relabelBoundary (pad hermitianData B) x) = x := by
  obtain ⟨X,a,h,-⟩ := has_outgoing x
  let n : BoundaryMaps sliceFunctor (Boundary.empty.{w} Component) X := ComponentMaps.nil (componentGerm)
    (germOf X)
  have k : GluesBoundaryPairs n n (𝟙 _) := by
    refine ⟨rfl,fun y => ⟨y,point_id y⟩,?_⟩
    intro u v huv
    rw [point_id,point_id] at huv
    exact Or.inl huv
  apply gluePair_eq o (a := a) _ k
  · rw [along_id]
    exact h
  · apply h.relabelBoundary
    unfold mapsBeforeGluing combine n
    erw [pad,pull_comp,pull_pair,pull_id,pull_append _ (dual_empty hermitianData),pull_unitR]

end Wormholes.Source.SmoothStack.GermRep.Bordism
