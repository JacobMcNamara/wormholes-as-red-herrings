module

public import Wormholes.SourceLocalSymmetryMap
public import Wormholes.SourceLocalRefine

/-!
# Equivariance of germs with respect to local actions

Use a common neighborhood of the subset. A map of germs has to
intertwine the two actions there, including their identifications of
the 𝓧-structures. The neighborhood is allowed to depend on the map.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Set GermRep Wormholes.Spatial Germ

universe u v h v' u' z k w b b'
section
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
  {SpatialFactor : Type b} {Q : Type b'} [TopologicalSpace SpatialFactor] [TopologicalSpace Q]

local notation "germOf" => Functor.obj (germs sources)

namespace TranslationRelation

variable {N N' : sources.XManifold} {M M' : Spacetime.{u} smoothModel}
  {c : M.ProductTimeCoordinate SpatialFactor} {c' : M'.ProductTimeCoordinate Q} {i : N.base ⟶ M}
    {j : N'.base ⟶ M'}
  (translations : TranslationRelation (sources := sources) c N i) (translations' : TranslationRelation
    (sources := sources) c' N' j)
  (conjugation : sources.Conjugation) (σ : ℝ →+ ℝ)

def EquivariantGerm {S : Set N.base.space} {T : Set N'.base.space}
    (e : germOf (onSet N S) ⟶ conjugation.germBar.obj (germOf (onSet N' T))) : Prop :=
  ∃ (X : sources.GermRep) (l : X ⟶ onSet N S) (r : X ⟶ conjugation.barGermRep.obj (onSet N' T)),
    shrink sources l ∧ (germs sources).map l ≫ e = (germs sources).map r ∧
      (translations.restrict l.arrow).Preserves translations' conjugation σ r.arrow

end TranslationRelation

end

variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {SpatialFactor : Type b} {Q : Type b'} [TopologicalSpace SpatialFactor] [TopologicalSpace Q]


namespace GermRep.Bordism.LocalCylinderModel

variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D : Boundary.{w} Component} (cylinderModel₁ : LocalCylinderModel sliceFunctor B SpatialFactor)
    (cylinderModel₂ : LocalCylinderModel sliceFunctor D Q)
  (conjugation : sources.Conjugation) (σ : ℝ →+ ℝ)
  (e : (GermRep.germs sources).obj cylinderModel₁.zeroSlice ≅ conjugation.germBar.obj ((GermRep.germs
    sources).obj cylinderModel₂.zeroSlice))

theorem equivariantGerm_iff (hs : Function.Bijective σ) :
    cylinderModel₁.translationRelation.EquivariantGerm cylinderModel₂.translationRelation conjugation σ (S :=
      cylinderModel₁.zeroSlice.carrier) (T := cylinderModel₂.zeroSlice.carrier) e.hom ↔
    ∃ (N : sources.XManifold) (a : N ⟶ cylinderModel₁.ambient) (ha : Function.Injective a.base.toFun)
      (h : cylinderModel₁.zeroSlice.carrier ⊆ range a.base.toFun)
      (j : (cylinderModel₁.refine a ha h).BarMap cylinderModel₂ conjugation σ),
      (cylinderModel₁.smallerIso a ha h).hom ≫ e.hom = j.zeroSlice := by
  constructor
  · rintro ⟨X,l,r,hl,he,hf⟩
    have h : cylinderModel₁.zeroSlice.carrier ⊆ range l.arrow.base.toFun := by
      intro x hx
      obtain ⟨y,_,hy⟩ := hl.2 hx
      exact ⟨y,hy⟩
    let U := cylinderModel₁.refine l.arrow hl.1 h
    let t : U.zeroSlice ⟶ X := {
      arrow := 𝟙 _
      valid := by
        intro x hx
        obtain ⟨y,hy,hxy⟩ := hl.2 (show l.arrow.base x ∈ cylinderModel₁.zeroSlice.carrier from hx)
        exact hl.1 hxy ▸ hy }
    have hl' : (cylinderModel₁.smallerIso l.arrow hl.1 h).hom = (germs sources).map t ≫
      (germs sources).map l := by
      rw [← Functor.map_comp]
      exact congrArg (germs sources).map (hom_ext (Category.id_comp _).symm)
    have eq : (cylinderModel₁.smallerIso l.arrow hl.1 h).hom ≫ e.hom = (germs sources).map (t ≫ r) := by
      erw [hl',Functor.map_comp,Category.assoc,he]
      rfl
    have _ : IsIso ((germs sources).map (t ≫ r)) := by
      rw [← eq]
      exact (cylinderModel₁.smallerIso l.arrow hl.1 h ≪≫ e).isIso_hom
    have p : U.translationRelation.Preserves cylinderModel₂.translationRelation conjugation σ (t ≫ r).arrow := by
      change U.translationRelation.Preserves cylinderModel₂.translationRelation conjugation σ (𝟙 _ ≫ r.arrow)
      erw [Category.id_comp]
      exact hf
    obtain ⟨j,hj⟩ := U.barMap_of_preserves cylinderModel₂ conjugation (t ≫ r) σ hs p
    exact ⟨X.ambient, l.arrow, hl.1, h, j, eq.trans (congrArg (germs sources).map hj.symm)⟩
  · rintro ⟨N,a,ha,h,j,he⟩
    exact ⟨_,cylinderModel₁.smaller a,j.localSlice,cylinderModel₁.smaller_shrink a ha
      h,he,j.intertwinesTranslations⟩

end GermRep.Bordism.LocalCylinderModel
end Wormholes.Source.SmoothStack
