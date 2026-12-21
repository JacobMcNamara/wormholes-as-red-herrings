module

public import Wormholes.SourceCylinderModelComponents

/-!
# Reindexing products with time translations

An inclusion of the ambient 𝓧-manifolds identifying the products
and the slices at time zero identifies the cylinder classes after
the same change of boundary identification at both ends. This
applies to permutations of the very same components. Isomorphic
spatial manifolds may have different chosen time translations.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Wormholes.Spatial Wormholes.Spatial.Germ Outward Outward.ComponentMaps
    TimeTranslationsOnProduct

universe u v h v' u' z k w b b'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
    Component ⥤ Slice sources boundaryModel}
  {B D : Boundary.{w} Component} {translations₁ translations₂ : CompactTimeTranslations.{u,v,h,v',u',b} sources}
  {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
    (sliceFunctor ⋙ Slice.forget sources boundaryModel)}

theorem TimeTranslationsOnProduct.Components.reindex_isIso {ι κ : Type w} (d : κ →
    CompactTimeTranslations.{u,v,h,v',u',b} sources)
    (e : ι ≃ κ) (q : Components (fun i => d (e i)) translations₁) (p : Components d translations₂) :
    IsIso (Components.subfamily d e e.injective q p).app := by
  apply (isIso_iff_base _).mpr
  apply Spacetime.isIso_of_bijective
  refine ⟨(Components.subfamily d e e.injective q p).injective, ?_⟩
  intro x
  obtain ⟨i,y,rfl⟩ := p.cover x
  obtain ⟨i,rfl⟩ := e.surjective i
  exact ⟨(q.leg i).app.base y, Components.subfamily_base d e e.injective q p i y⟩

namespace Bordism

local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

theorem CylinderModel.cylinder_change
    {SpatialFactor : Type b} {P' : Type b'} [TopologicalSpace SpatialFactor] [TopologicalSpace P']
    [CompactSpace SpatialFactor] [CompactSpace P'] (cylinderModel₁ : CylinderModel sliceFunctor B
      SpatialFactor) (cylinderModel₂ : CylinderModel sliceFunctor D P')
    (u : B ⟶ D) (j : cylinderModel₁.translations.Inclusion cylinderModel₂.translations) (hj : IsIso j.app)
    (hm : post (componentGerm) cylinderModel₁.origin j.zeroSlice = ComponentMaps.pull (componentGerm) u
      cylinderModel₂.origin)
    (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow) {t : ℝ} (ht : 0 < t) :
    change hermitianData u u (cylinderModel₁.cylinder o ht) = cylinderModel₂.cylinder o ht := by
  let g := (germs sources).mapIso (TimeTranslationsOnProduct.Reflect.restrictIso (X :=
    cylinderModel₁.translations.cylinderRegion t)
    (Y := cylinderModel₂.translations.cylinderRegion t) (asIso j.app) (j.cylinderRegion_iff t))
  have h := (cylinderModel₁.origin_boundary o ht).transport g
  have eg : g.hom = j.cylinderRegion t := rfl
  rw [eg, ← post_comp, ← post_comp, j.start, j.finish, post_comp, post_comp, hm,
    post_pull, post_pull] at h
  rw [← incoming_outgoing]
  exact ((h.relabelOutgoing u _ rfl).relabelIncoming u _ rfl).eq (cylinderModel₂.origin_boundary o ht)

namespace ConnectedCylinderModels

variable (S : ConnectedCylinderModels.{u,v,h,v',u',z,k,w,b} sliceFunctor)
  (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow) {t : ℝ}

/-- A singleton assembled as a coproduct gives back the original cylinder. -/
theorem singleton_cylinder (X : Component)
    (q : Components (S.family (Boundary.singleton X)) translations₁) (ht : 0 < t) :
    (S.model X).cylinder o ht = (S.cylinderModel q).cylinder o ht := by
  apply (S.model X).cylinder_eq (S.cylinderModel q) (q.leg PUnit.unit) _ o ht
  funext i
  cases i
  exact (S.origin q PUnit.unit).symm

/-- The change of boundary identification can be chosen independently of β. -/
theorem cylinder_reindex (q : Components (S.family B) translations₁) (p : Components (S.family D) translations₂)
    (e : B.Index ≃ D.Index) (h : ∀ i, B.piece i = D.piece (e i)) :
    ∃ u : B ⟶ D, ∀ {t : ℝ} (ht : 0 < t),
      change hermitianData u u ((S.cylinderModel q).cylinder o ht) = (S.cylinderModel p).cylinder o ht := by
  obtain ⟨ι, f⟩ := B
  change ι ≃ D.Index at e
  have hf : f = D.piece ∘ e := funext h
  subst f
  let B' : Boundary.{w} Component := ⟨ι, D.piece ∘ e⟩
  let u : B' ⟶ D := ⟨e, fun _ => Iso.refl _⟩
  let j := Components.subfamily (S.family D) e e.injective q p
  have hj : IsIso j.app := Components.reindex_isIso (S.family D) e q p
  refine ⟨u, fun ht => (S.cylinderModel q).cylinder_change (S.cylinderModel p) u j hj ?_ o ht⟩
  funext i
  change (S.cylinderModel q).origin i ≫ j.zeroSlice =
    (componentGerm).map (𝟙 (D.piece (e i))) ≫ (S.cylinderModel p).origin (e i)
  erw [(componentGerm).map_id, Category.id_comp]
  erw [S.origin q, S.origin p, Category.assoc _ (q.leg i).zeroSlice,
    Components.subfamily_zeroSlice (S.family D) e e.injective q p i]
  rfl

end ConnectedCylinderModels
end Bordism
end Wormholes.Source.SmoothStack.GermRep
