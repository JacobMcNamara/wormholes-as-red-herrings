module

public import Wormholes.PinCStripInverseDerivative
public import Wormholes.PinPlusAtlasEquiv
public import Wormholes.GermTemporalOverlap

/-!
# Inverse on coupled collars of equal width

The inverse change of charts uses inverse multipliers over the inverse
spatial homeomorphism. The frame law follows by cancellation of spatial
derivatives. The complex determinant line transformation reverses the difference
of connection forms along any path.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

open Set Filter
open scoped Topology

variable {V M VectorSpace ChartIndex M' E' J' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M] [TopologicalSpace M']
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {b : ℝ} {cover : ChartIndex → Set M} {U' : J' → Set M'}
  {coframes : TimeDependentCoframes V VectorSpace cover b} {coframes' : TimeDependentCoframes V E' U' b}
    {f : M → M'}
  (d : StripMap coframes coframes' le_rfl f) (hf : IsHomeomorph f)

local notation "r₀" => hf.homeomorph.symm
local notation "F" => stripBase (le_refl b) f
local notation "inverseStripMap" => stripBase (le_refl b) (r₀)


theorem strip_right_inverse (p : Times b × M') : F (inverseStripMap p) = p :=
  Prod.ext rfl (hf.homeomorph.apply_symm_apply _)

theorem strip_left_inverse (p : Times b × M) : inverseStripMap (F p) = p :=
  Prod.ext rfl (hf.homeomorph.symm_apply_apply _)

theorem inverse_tangent (j : J') (i : ChartIndex) (p : Times b × M') (hy : p.2 ∈ U' j)
    (hx : r₀ p.2 ∈ cover i) (t : ℝ) (v : E') :
    frame V ((d.atlas.change i j (inverseStripMap p))⁻¹) (coframes'.coframeAt j p (t,v)) =
      coframes.coframeAt i (inverseStripMap p) (t, fderiv ℝ (coframes.chart i ∘ r₀ ∘ (coframes'.chart j).symm)
        (coframes'.chart j p.2) v) := by
  have hr : f (r₀ p.2) = p.2 := hf.homeomorph.apply_symm_apply _
  have hd := d.tangent i j (inverseStripMap p) hx (show f (r₀ p.2) ∈ U' j by rwa [hr]) t
    (fderiv ℝ (coframes.chart i ∘ r₀ ∘ (coframes'.chart j).symm) (coframes'.chart j p.2) v)
  rw [strip_right_inverse hf] at hd
  have he := (d.inverse_spatial hf j i p.2 hy hx).2 v
  change fderiv ℝ _ (coframes.chart i (inverseStripMap p).2) _ = v at he
  rw [he] at hd
  rw [map_inv, ← hd]
  exact (frame V (d.atlas.change i j (inverseStripMap p))).symm_apply_apply _

theorem inverse_connection (j : J') (i : ChartIndex) (p : ℝ → Times b × M') (s : ℝ)
    (u : ℝ × E') (v : ℝ × VectorSpace) (hy : (p s).2 ∈ U' j) (hx : r₀ (p s).2 ∈ cover i)
    (hp : ContinuousAt p s) (hu : HasDerivAt (inChart (coframes'.chart j) ∘ p) u s)
    (hv : HasDerivAt (inChart (coframes.chart i) ∘ inverseStripMap ∘ p) v s) :
    HasDerivAt (fun r => (determinantCharacter V ((d.atlas.change i j (inverseStripMap (p r)))⁻¹) : ℂ))
      (↑(coframes'.connectionForm j (inChart (coframes'.chart j) (p s)) u -
          coframes.connectionForm i (inChart (coframes.chart i) (inverseStripMap (p s))) v) * Complex.I *
        (determinantCharacter V ((d.atlas.change i j (inverseStripMap (p s)))⁻¹) : ℂ)) s := by
  have hr : f (r₀ (p s).2) = (p s).2 := hf.homeomorph.apply_symm_apply _
  have hu' : HasDerivAt (inChart (coframes'.chart j) ∘ F ∘ inverseStripMap ∘ p) u s := by
    rwa [show F ∘ inverseStripMap ∘ p = p from funext fun r => strip_right_inverse hf (p r)]
  have hd := d.connection i j (inverseStripMap ∘ p) s v u hx (show f (r₀ (p s).2) ∈ U' j by rwa [hr])
    ((continuous_stripBase le_rfl (r₀).continuous).continuousAt.comp hp) hv hu'
  simp only [Function.comp_apply, strip_right_inverse hf] at hd
  simp only [map_inv]
  exact Wormholes.Spatial.Germ.Cylinder.transition_deriv_inv
    (g := fun r => determinantCharacter V (d.atlas.change i j (inverseStripMap (p r)))) hd

/-- The inverse requires no extra hypothesis on the inverse differential. -/
def inverse : StripMap coframes' coframes le_rfl (r₀) where
  cont := (r₀).continuous
  atlas := d.atlas.inverseMap (inverseStripMap) (strip_right_inverse hf)
  local_cont j i := by
    refine ((d.local_cont i j).comp
      (continuous_stripBase le_rfl (r₀).continuous).continuousOn ?_).inv
    intro p hp
    exact ⟨hp.2, show F (inverseStripMap p) ∈ tubeSets U' b j from (strip_right_inverse hf p).symm ▸ hp.1⟩
  spatial j i y hy hx := (d.inverse_spatial hf j i y hy hx).1
  tangent := d.inverse_tangent hf
  connection := d.inverse_connection hf

theorem inverse_change (j : J') (i : ChartIndex) (p : Times b × M') :
    (d.inverse hf).atlas.change j i p = (d.atlas.change i j (p.1,r₀ p.2))⁻¹ := rfl

end Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap
