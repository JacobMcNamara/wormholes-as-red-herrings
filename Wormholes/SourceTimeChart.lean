module

public import Wormholes.SourceSite
public import Wormholes.GermCylinder

/-!
# A time coordinate on the whole product ℝ × B

This auxiliary construction starts with a spacetime M identified
with ℝ × B and translations defined on all of M.
`timeTranslation t` sends (τ,x) to (τ+t,x). Translating the
inclusion of any neighborhood of the zero slice gives a cover of M.
For the local formulation of §3.2.1 see `TimeCoordinate`.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open CategoryTheory

universe u v h b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

structure ProductTimeCoordinate (M : Spacetime.{u} smoothModel) (SpatialFactor : Type b)
    [TopologicalSpace SpatialFactor] where
  coordinates : M.space ≃ₜ ℝ × SpatialFactor
  timeTranslation : ℝ → (M ⟶ M)
  coord : ∀ t x, coordinates (timeTranslation t x) = (t + (coordinates x).1, (coordinates x).2)

namespace ProductTimeCoordinate

variable {M U : Spacetime.{u} smoothModel} {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]
  (timeCoordinate : ProductTimeCoordinate M SpatialFactor)

theorem zero : timeCoordinate.timeTranslation 0 = 𝟙 M := by
  apply hom_ext
  intro x
  apply timeCoordinate.coordinates.injective
  rw [timeCoordinate.coord, zero_add, id_apply]

theorem comp (s t : ℝ) : timeCoordinate.timeTranslation s ≫ timeCoordinate.timeTranslation t =
    timeCoordinate.timeTranslation (t + s) := by
  apply hom_ext
  intro x
  apply timeCoordinate.coordinates.injective
  rw [comp_apply, timeCoordinate.coord, timeCoordinate.coord, timeCoordinate.coord]
  exact Prod.ext (add_assoc t s (timeCoordinate.coordinates x).1).symm rfl

def timeTranslationIso (t : ℝ) : M ≅ M where
  hom := timeCoordinate.timeTranslation t
  inv := timeCoordinate.timeTranslation (-t)
  hom_inv_id := by rw [timeCoordinate.comp, neg_add_cancel, timeCoordinate.zero]
  inv_hom_id := by rw [timeCoordinate.comp, add_neg_cancel, timeCoordinate.zero]

instance timeTranslation_isIso (t : ℝ) : IsIso (timeCoordinate.timeTranslation t) :=
    (timeCoordinate.timeTranslationIso t).isIso_hom

def translate (i : U ⟶ M) (a : ℝ) : U ⟶ M := i ≫ timeCoordinate.timeTranslation a

theorem cover (i : U ⟶ M) (h : timeCoordinate.coordinates ⁻¹' Cylinder.zero SpatialFactor ⊆ Set.range i.toFun) :
    Sieve.ofArrows (fun _ : ℝ => U) (timeCoordinate.translate i) ∈ site smoothModel M := by
  apply (mem_site_iff _).mpr
  intro x
  have h0 : timeCoordinate.coordinates.symm (0,(timeCoordinate.coordinates x).2) ∈ timeCoordinate.coordinates
    ⁻¹' Cylinder.zero SpatialFactor := by
    rw [Set.mem_preimage, timeCoordinate.coordinates.apply_symm_apply]
    rfl
  obtain ⟨y,hy⟩ := h h0
  refine ⟨U,timeCoordinate.translate i (timeCoordinate.coordinates x).1,
    Sieve.ofArrows_mk (fun _ : ℝ => U) (timeCoordinate.translate i) (timeCoordinate.coordinates x).1,y,?_⟩
  apply timeCoordinate.coordinates.injective
  rw [translate, comp_apply, timeCoordinate.coord, hy, timeCoordinate.coordinates.apply_symm_apply, add_zero]

theorem translate_add (i : U ⟶ M) (a b : ℝ) :
    timeCoordinate.translate i a ≫ timeCoordinate.timeTranslation b = timeCoordinate.translate i (b + a) := by
  unfold translate
  rw [Category.assoc, timeCoordinate.comp]

theorem overlap (i : U ⟶ M) (a b : ℝ) {Y : Spacetime.{u} smoothModel} (p q : Y ⟶ U) :
    p ≫ timeCoordinate.translate i a = q ≫ timeCoordinate.translate i b ↔ p ≫ i ≫
      timeCoordinate.timeTranslation (a - b) = q ≫ i := by
  symm
  refine (cancel_mono (timeCoordinate.timeTranslation b)).symm.trans ?_
  rw [Category.assoc, Category.assoc, timeCoordinate.comp, add_sub_cancel, Category.assoc]
  rfl

end ProductTimeCoordinate

end Wormholes.Spatial.Germ.Spacetime
