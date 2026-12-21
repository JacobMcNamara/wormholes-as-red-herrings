module

public import Wormholes.SourceTimeTranslationsComponents

/-!
# Combining the arrows of time on the components at time zero
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}

open Set
universe b w
local notation "germOf" => Functor.obj (germs sources)

def zeroSliceSides {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] (translations₁ :
    TimeTranslationsOnProduct sources SpatialFactor) : Sides translations₁.zeroSlice.carrier where
  future := translations₁.coordinates ⁻¹' (Cylinder.sides SpatialFactor).future
  past := translations₁.coordinates ⁻¹' (Cylinder.sides SpatialFactor).past
  open_future := (Cylinder.sides SpatialFactor).open_future.preimage translations₁.coordinates.continuous
  open_past := (Cylinder.sides SpatialFactor).open_past.preimage translations₁.coordinates.continuous
  accum_future := by
    rw [← translations₁.coordinates.preimage_closure]
    exact preimage_mono (Cylinder.sides SpatialFactor).accum_future
  accum_past := by
    rw [← translations₁.coordinates.preimage_closure]
    exact preimage_mono (Cylinder.sides SpatialFactor).accum_past
  local_sides x h :=
    (translations₁.coordinates.continuous.tendsto x).eventually ((Cylinder.sides SpatialFactor).local_sides _ h)

def zeroSliceFace {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] [CompactSpace SpatialFactor]
    (translations₁ : TimeTranslationsOnProduct sources SpatialFactor) : CoorientedGermRep sources :=
  ⟨translations₁.zeroSlice,translations₁.compact_zeroSlice,translations₁.zeroSliceSides⟩

namespace Components
variable {ι : Type w} {D E' : ι → CompactTimeTranslations.{u,v,h,v',u',b} sources}
  {translations₂ translations₃ : CompactTimeTranslations.{u,v,h,v',u',b} sources}

variable (q : Components D translations₂) (B : ι → CoorientedGermRep sources)
  (j : ∀ i : ι, (germs sources).obj (B i).germRep ≅ (germs sources).obj (D i).translations.zeroSlice)

theorem boundaryUnion_universal {Y : (shrink sources).Localization} (f : ∀ i, germOf (B i).germRep ⟶ Y) :
    ∃! m : germOf translations₂.translations.zeroSlice ⟶ Y, ∀ i, ((j i).hom ≫ (q.leg i).zeroSlice) ≫ m =
      f i := by
  obtain ⟨m,hm,hu⟩ := q.zeroSlice_universal fun i => (j i).inv ≫ f i
  refine ⟨m,fun i => ?_,fun n hn => hu n fun i => ?_⟩
  · rw [Category.assoc,hm,Iso.hom_inv_id_assoc]
  · rw [← hn i,Category.assoc,Iso.inv_hom_id_assoc]

/-- Precomposing a leg by a side-preserving boundary identification does not change
the omitted-side test, in either time direction. -/
theorem boundaryUnion_side {S X Y Z : sources.GermRep} (e : germOf S ≅ germOf X)
    {s : Set S.ambient.base.space} {t : Set X.ambient.base.space}
    (h : CarriesSide e.hom s t) (l : germOf X ⟶ germOf Y) (f : germOf Y ⟶ germOf Z) :
    OmitsSide (l ≫ f) t ↔ OmitsSide ((e.hom ≫ l) ≫ f) s := by
  rw [Category.assoc]
  refine ⟨fun a => a.pre h, fun a => ?_⟩
  have k := a.pre h.symm
  rwa [Iso.inv_hom_id_assoc] at k

def boundaryUnion
    (hf : ∀ i, CarriesSide (S := (B i).germRep) (X := (D i).translations.zeroSlice)
      (j i).hom (B i).sides.future (D i).translations.zeroSliceSides.future)
    (hp : ∀ i, CarriesSide (S := (B i).germRep) (X := (D i).translations.zeroSlice)
      (j i).hom (B i).sides.past (D i).translations.zeroSliceSides.past) :
    BoundaryUnion B where
  apex := translations₂.translations.zeroSliceFace
  leg i := (j i).hom ≫ (q.leg i).zeroSlice
  cover := by
    intro x
    obtain ⟨i,y,rfl⟩ := q.zeroSlice_cover x
    obtain ⟨z,hz⟩ := (homeomorph (j i)).surjective y
    refine ⟨i,z,?_⟩
    exact (point_comp (j i).hom (q.leg i).zeroSlice z).trans
      (congrArg (point (q.leg i).zeroSlice) hz)
  universal f := q.boundaryUnion_universal B j f
  future f := (q.future f).trans (forall_congr' fun i =>
    boundaryUnion_side (j i) (hf i) (q.leg i).zeroSlice f)
  past f := (q.past f).trans (forall_congr' fun i =>
    boundaryUnion_side (j i) (hp i) (q.leg i).zeroSlice f)

end Components
end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct
