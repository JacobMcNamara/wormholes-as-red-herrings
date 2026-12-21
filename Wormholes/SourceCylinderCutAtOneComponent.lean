module

public import Wormholes.SourceShortCutMaps
public import Wormholes.SourceShortCylinderSymmetries

/-!
# Cutting off a cylinder at a single outgoing component

Keep the image of the removed cylinder region, the new outgoing boundary identification, and both
attaching maps. The occupied region may be required to avoid any
prescribed closed set containing the rest of the boundary.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Slice

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {boundaryModel : Set ModelSpace} {X Y : Slice sources boundaryModel} {s t : ℝ}
open Set LocalTimeTranslations

local notation "germOf" => Functor.obj (germs sources)

open Filter
open scoped Topology
variable {Z : sources.GermRep} {U V : Set Z.ambient.base.space}

structure SelfBordismRep.Removal (a : SelfBordismRep X) (f : germOf X.germRep ⟶ germOf Z)
    (U V : Set Z.ambient.base.space) where
  core : Set Z.ambient.base.space
  compact : IsCompact core
  sub_core : core ⊆ Z.carrier
  cutBoundary : germOf X.germRep ⟶ germOf (onSet Z.ambient core)
  right : germOf a.region ⟶ germOf Z
  injective : Function.Injective (point right)
  outgoing : OmitsSide cutBoundary X.sides.future
  away : Disjoint V (spatialImage right)
  cover : Z.carrier = core ∪ spatialImage right
  meet : core ∩ spatialImage right = spatialImage (X := onSet Z.ambient core) cutBoundary
  boundary : frontier core = U ∪ spatialImage (X := onSet Z.ambient core) cutBoundary
  agree_on_cut : cutBoundary ≫ sub Z.ambient sub_core = a.incomingMap ≫ right
  recovers : a.outgoingMap ≫ right = f

namespace TranslationCollar

theorem removable (d : X.TranslationCollar) (f : germOf X.germRep ⟶ germOf Z)
    (hf : Function.Injective (point f)) (ho : OmitsSide f X.sides.future)
    (hv : IsClosed V) (hd : Disjoint V (spatialImage f)) (hu : U ⊆ V)
    (hZ : IsCompact Z.carrier) (he : frontier Z.carrier = U ∪ spatialImage f) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : d.action.Short t, Nonempty ((shortCylinder h).Removal f U V) := by
  let _ := isCompact_iff_compactSpace.mp X.compact
  let _ := X.connected.nonempty.to_subtype
  let g : germOf d.action.zeroSlice ⟶ germOf Z := d.identifyZeroSlice.inv ≫ f
  have hg : Function.Injective (point g) := Cut.iso_pre d.identifyZeroSlice.symm hf
  have him : spatialImage g = spatialImage f := spatialImage_pre_iso d.identifyZeroSlice.symm f
  have hgo : OmitsSide g (d.patch.coord ⁻¹' (Cylinder.sides X.germRep.carrier).future) :=
    ho.pre d.identifyZeroSlice_future.symm
  have hc := cuts (translations := d.action) g hg hgo hv (by rw [him]; exact hd) hu hZ
    (by rw [him]; exact he)
  filter_upwards [hc] with t ht
  intro h
  obtain ⟨m,hm⟩ := ht h
  let u : germOf X.germRep ⟶ germOf m.core := d.identifyZeroSlice.hom ≫ m.cutBoundary
  have he₁ : spatialImage (X := m.core) u = m.chart.imageSet (d.action.face t).carrier :=
    (spatialImage_pre_iso d.identifyZeroSlice m.cutBoundary).trans m.image_cutBoundary
  refine ⟨⟨m.coreSet,m.compact,m.core_sub,u,m.right,m.right_injective,
    m.omits.pre d.identifyZeroSlice_future,?_,?_,?_,?_,?_,?_⟩⟩
  · erw [m.image_right]
    exact m.away
  · erw [m.image_right]
    exact m.cover
  · erw [m.image_right,he₁]
    exact m.meet
  · erw [he₁]
    exact m.boundary
  · change (d.identifyZeroSlice.hom ≫ m.cutBoundary) ≫ m.left = (d.identifyZeroSlice.hom ≫ start m.short) ≫
      m.right
    erw [Category.assoc,m.agree_on_cut,Category.assoc]
    rfl
  · change (d.identifyZeroSlice.hom ≫ finish m.short) ≫ m.right = f
    erw [Category.assoc,m.finish_right,hm]
    exact d.identifyZeroSlice.hom_inv_id_assoc _

end TranslationCollar
end Wormholes.Source.SmoothStack.GermRep.Slice
