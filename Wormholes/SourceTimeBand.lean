module

public import Wormholes.SourceTimeChart

/-!
# Small translations inside a time band

Restricting to a band of positive radius preserves coverage of the
central slice. Any translation taking one nonempty test patch into
another inside the band has magnitude less than its width.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime.ProductTimeCoordinate

open CategoryTheory TopologicalSpace

universe u v h b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {M U : Spacetime.{u} smoothModel} {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]
  (c : M.ProductTimeCoordinate SpatialFactor) (i : U ⟶ M)

def band (r : ℝ) : Opens U.space :=
  ⟨{p | |(c.coordinates (i p)).1| < r},
    isOpen_lt (c.coordinates.continuous.comp i.continuous).fst.abs continuous_const⟩

theorem band_cover {r : ℝ} (hr : 0 < r)
    (h : c.coordinates ⁻¹' Cylinder.zero SpatialFactor ⊆ Set.range i.toFun) :
    c.coordinates ⁻¹' Cylinder.zero SpatialFactor ⊆ Set.range (U.incl (c.band i r) ≫ i).toFun := by
  intro x hx
  obtain ⟨p,rfl⟩ := h hx
  refine ⟨⟨p,?_⟩,rfl⟩
  change |(c.coordinates (i p)).1| < r
  rw [show (c.coordinates (i p)).1 = 0 from hx,abs_zero]
  exact hr

theorem small_translation (r t : ℝ) {Y : Spacetime.{u} smoothModel} [Nonempty Y.space]
    (p q : Y ⟶ U.openPart (c.band i r))
    (he : p ≫ (U.incl (c.band i r) ≫ i) ≫ c.timeTranslation t = q ≫ U.incl (c.band i r) ≫ i) :
    |t| < r + r := by
  obtain ⟨y⟩ := ‹Nonempty Y.space›
  have e : c.timeTranslation t (i (p y).val) = i (q y).val := congrArg (fun f : Y ⟶ M => f y) he
  have ht : t + (c.coordinates (i (p y).val)).1 = (c.coordinates (i (q y).val)).1 :=
    congrArg Prod.fst ((c.coord t _).symm.trans (congrArg c.coordinates e))
  calc
    |t| = |(c.coordinates (i (q y).val)).1 - (c.coordinates (i (p y).val)).1| := by rw [← ht,add_sub_cancel_right]
    _ ≤ |(c.coordinates (i (q y).val)).1| + |(c.coordinates (i (p y).val)).1| := abs_sub _ _
    _ < r + r := add_lt_add (q y).property (p y).property

end Wormholes.Spatial.Germ.Spacetime.ProductTimeCoordinate
