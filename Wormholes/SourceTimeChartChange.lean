module

public import Wormholes.GermCoverAtlas
public import Wormholes.SourceTimeOverlap

/-!
# Extending changes of time coordinates

Given a smooth comparison over a neighborhood of the zero section, the
formula in time coordinates determines a unique smooth comparison on
the whole product. Local smoothness on all translates suffices. No
differentiable structure on the spatial factors is used.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime.ProductTimeCoordinate

open CategoryTheory

universe u v h b b'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {M N U : Spacetime.{u} smoothModel} {SpatialFactor : Type b} {Q : Type b'}
  [TopologicalSpace SpatialFactor] [TopologicalSpace Q]
  (timeCoordinate₁ : ProductTimeCoordinate M SpatialFactor) (timeCoordinate₂ : ProductTimeCoordinate N Q)
  (i : U ⟶ M) (j : U ⟶ N) (σ : ℝ →+ ℝ) (f : SpatialFactor → Q)
  (h : timeCoordinate₁.coordinates ⁻¹' Cylinder.zero SpatialFactor ⊆ Set.range i.toFun)
  (e : ∀ x, timeCoordinate₂.coordinates (j x) = (σ (timeCoordinate₁.coordinates (i x)).1,
    f (timeCoordinate₁.coordinates (i x)).2))

def change : M ⟶ N where
  toFun x := timeCoordinate₂.coordinates.symm (σ (timeCoordinate₁.coordinates x).1,
    f (timeCoordinate₁.coordinates x).2)
  etale := by
    intro x
    obtain ⟨y,hy⟩ := h (show timeCoordinate₁.coordinates.symm (0,(timeCoordinate₁.coordinates x).2) ∈
      timeCoordinate₁.coordinates ⁻¹' Cylinder.zero SpatialFactor by
      rw [Set.mem_preimage, timeCoordinate₁.coordinates.apply_symm_apply]; rfl)
    let t := (timeCoordinate₁.coordinates x).1
    have ht : (i ≫ timeCoordinate₁.timeTranslation t) y = x := by
      apply timeCoordinate₁.coordinates.injective
      rw [comp_apply, timeCoordinate₁.coord, hy, timeCoordinate₁.coordinates.apply_symm_apply]
      simp [t]
    rw [← ht]
    apply CoverAtlas.etale_of_lift smoothModel ((i ≫ timeCoordinate₁.timeTranslation t).etale y)
      (j ≫ timeCoordinate₂.timeTranslation (σ t)).etale
    intro z
    apply timeCoordinate₂.coordinates.injective
    rw [comp_apply, comp_apply, timeCoordinate₂.coordinates.apply_symm_apply, timeCoordinate₂.coord, e,
      timeCoordinate₁.coord]
    simp

theorem change_coord (x : M.space) :
    timeCoordinate₂.coordinates (timeCoordinate₁.change timeCoordinate₂ i j σ f h e x) =
      (σ (timeCoordinate₁.coordinates x).1, f (timeCoordinate₁.coordinates x).2) :=
  timeCoordinate₂.coordinates.apply_symm_apply _

theorem change_comp : i ≫ timeCoordinate₁.change timeCoordinate₂ i j σ f h e = j :=
  hom_ext fun x => timeCoordinate₂.coordinates.injective ((timeCoordinate₁.change_coord timeCoordinate₂ i j
    σ f h e (i x)).trans (e x).symm)

theorem change_timeTranslation (t : ℝ) :
    timeCoordinate₁.timeTranslation t ≫ timeCoordinate₁.change timeCoordinate₂ i j σ f h e =
      timeCoordinate₁.change timeCoordinate₂ i j σ f h e ≫ timeCoordinate₂.timeTranslation (σ t) := by
  apply hom_ext
  intro x
  apply timeCoordinate₂.coordinates.injective
  rw [comp_apply, comp_apply, timeCoordinate₂.coord, timeCoordinate₁.change_coord,
    timeCoordinate₁.change_coord, timeCoordinate₁.coord]
  simp

theorem change_unique (g : M ⟶ N) (hi : i ≫ g = j)
    (hg : ∀ t, timeCoordinate₁.timeTranslation t ≫ g = g ≫ timeCoordinate₂.timeTranslation (σ t)) : g =
      timeCoordinate₁.change timeCoordinate₂ i j σ f h e := by
  apply hom_ext
  intro x
  obtain ⟨y,hy⟩ := h (show timeCoordinate₁.coordinates.symm (0,(timeCoordinate₁.coordinates x).2) ∈
    timeCoordinate₁.coordinates ⁻¹' Cylinder.zero SpatialFactor by
    rw [Set.mem_preimage, timeCoordinate₁.coordinates.apply_symm_apply]; rfl)
  have ht : (i ≫ timeCoordinate₁.timeTranslation (timeCoordinate₁.coordinates x).1) y = x := by
    apply timeCoordinate₁.coordinates.injective
    rw [comp_apply, timeCoordinate₁.coord, hy, timeCoordinate₁.coordinates.apply_symm_apply]
    simp
  rw [← ht, ← comp_apply, ← comp_apply, Category.assoc, Category.assoc, hg,
    timeCoordinate₁.change_timeTranslation timeCoordinate₂ i j σ f h e, ← Category.assoc, ← Category.assoc,
      timeCoordinate₁.change_comp, hi]

theorem isIso_change (hs : Function.Bijective σ) (hf : Function.Bijective f) :
    IsIso (timeCoordinate₁.change timeCoordinate₂ i j σ f h e) :=
  isIso_of_bijective _ (timeCoordinate₂.coordinates.symm.bijective.comp ((hs.prodMap hf).comp
    timeCoordinate₁.coordinates.bijective))

def changeIso (hs : Function.Bijective σ) (hf : Function.Bijective f) : M ≅ N := by
  have _ := timeCoordinate₁.isIso_change timeCoordinate₂ i j σ f h e hs hf
  exact asIso (timeCoordinate₁.change timeCoordinate₂ i j σ f h e)

end Wormholes.Spatial.Germ.Spacetime.ProductTimeCoordinate
