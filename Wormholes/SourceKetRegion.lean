module

public import Wormholes.SourceOverlapComposition
public import Wormholes.SpatialKetBraMaps

/-!
# Boundary identifications of the ket bordism (3.31)

From N : A ⟶ B form |N⟩_Bord : ∅ ⟶ B ⊔ Ā. Keep the identification
at B and precompose the identification at A with ρ_A⁻¹. For the
underlying map of germs, forget the arrow of time. The two maps
are then outgoing boundary identifications of the same region.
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

open Outward.Realization

def rhoInvGerm (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm)) (i : Component) :
    germOf (sliceFunctor.obj (hermitianData.bar.obj i)).germRep ≅ germOf (sliceFunctor.obj i).germRep :=
  ((componentGerm).mapIso (hermitianData.rho.app i) ≪≫ forgetArrow.underlyingIso.app (hermitianData.bar.obj
    i)).symm

/-- On component i the boundary identification in (3.31) is obtained
by precomposing with the germ underlying ρ⁻¹. -/
theorem pullRhoInv_component (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm))
    (a : BoundaryMaps sliceFunctor B X) (i : B.Index) :
    forgetArrow.pullRhoInv B (germOf X) a i = (rhoInvGerm (sliceFunctor := sliceFunctor) forgetArrow
      (B.piece i)).hom ≫ a i := by
  have h := forgetArrow.pullRho_pullRhoInv (A := B) (T := germOf X) a
  rw [rho_family] at h
  let e := rhoInvGerm (sliceFunctor := sliceFunctor) forgetArrow (B.piece i)
  have k : e.inv ≫ forgetArrow.pullRhoInv B (germOf X) a i = a i := by
    unfold e rhoInvGerm
    erw [Iso.symm_inv,Iso.trans_hom,Category.assoc]
    exact congrFun h i
  calc
    _ = e.hom ≫ e.inv ≫ forgetArrow.pullRhoInv B (germOf X) a i := (e.hom_inv_id_assoc _).symm
    _ = _ := by rw [k]

abbrev ketBoundaryMaps (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm))
    (a : BoundaryMaps sliceFunctor B X) (b : BoundaryMaps sliceFunctor D X) :
    BoundaryMaps sliceFunctor (D.sum ((Boundary.map hermitianData.bar).obj B)) X :=
  combine b (forgetArrow.pullRhoInv B (germOf X) a)

variable {f : XBordism sliceFunctor hermitianData B D} {a : BoundaryMaps sliceFunctor B X}
  {b : BoundaryMaps sliceFunctor D X}

theorem outgoing_ketBordism (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
    (h : RepresentsBordism forgetArrow f a b) :
    OutgoingBoundary (ketBoundaryMaps forgetArrow a b) := by
  have k := boundaryIdentifications_of_represents o h.ket
  refine ⟨k.compact,k.outgoingEmbedded,k.outgoing,?_⟩
  erw [k.boundary,boundaryImage_empty,empty_union]

def ketPreparation (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
    (h : RepresentsBordism forgetArrow f a b) :
    Filling sliceFunctor (D.sum ((Boundary.map hermitianData.bar).obj B)) :=
  ⟨X,ketBoundaryMaps forgetArrow a b,outgoing_ketBordism o h⟩

theorem ketPreparation_rep (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
    (h : RepresentsBordism forgetArrow f a b) :
    (ketPreparation o h).Represents forgetArrow (ketBordism hermitianData B D f) :=
  h.ket

namespace Filling

variable (conjugation : sources.Conjugation) (ρ : Reflection conjugation sliceFunctor) (boundaryUnion :
  BoundaryUnion (boundaryComponents sliceFunctor B)) (x : Filling sliceFunctor B)

def dualRegion (h : BoundaryIdentifications (x.reflected conjugation ρ)
    (blank sliceFunctor (conjugation.barGermRep.obj x.region))) :
    RegionWithBoundaryMap boundaryUnion.apex.germRep where
  region := conjugation.barGermRep.obj x.region
  compact := h.compact
  boundaryMap := boundaryUnion.desc (x.reflected conjugation ρ)
  injective := boundaryUnion.injective_desc _ h.incomingEmbedded.inj h.incomingEmbedded.disjoint
  boundary := by
    erw [h.boundary,boundaryImage_empty,union_empty,boundaryUnion.image_desc]
    rfl

end Filling

end Wormholes.Source.SmoothStack.GermRep.Bordism
