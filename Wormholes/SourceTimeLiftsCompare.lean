module

public import Wormholes.SourceTimeLiftsBand

/-!
# Comparing lifts that agree near the central slice

Only the parts of each small step whose endpoints lie in the comparison
band are used. Disagreement away from that band is immaterial.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}

universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {M : Spacetime.{u} smoothModel}
  {c : M.ProductTimeCoordinate SpatialFactor} {N : sources.XManifold} {i : N.base ⟶ M}

open GermRep

namespace TimeTranslationLifts
variable {ε : ℝ} {hi : Function.Injective i.toFun}
  (translationLifts₁ : TimeTranslationLifts (sources := sources) c N i hi ε) {Y : sources.XManifold}

variable {δ r s : ℝ} (translationLifts₂ : TimeTranslationLifts (sources := sources) c N i hi δ)

theorem band_mono (c : M.ProductTimeCoordinate SpatialFactor) (i : N.base ⟶ M) (p : r ≤ s) :
    c.band i r ≤ c.band i s := by
  intro x hx
  exact lt_of_lt_of_le (show |(c.coordinates (i x)).1| < r from hx) p

/-- Agreement of the full 𝓧-isomorphisms on the common subdomain. -/
def Agree (r : ℝ) : Prop :=
  ∀ (t : ℝ) (ht : |t| < ε) (ht' : |t| < δ) {X : sources.XManifold}
    (u : X ⟶ part N (c.domain i t)),
    Set.range (u ≫ enter N (c.domain i t)).base.toFun ⊆ c.band i r →
    Set.range (u ≫ translationLifts₁.translateOnOverlap t ht).base.toFun ⊆ c.band i r →
    u ≫ translationLifts₁.translateOnOverlap t ht = u ≫ translationLifts₂.translateOnOverlap t ht'

theorem agree_refl (r : ℝ) : translationLifts₁.Agree translationLifts₁ r := fun _ _ _ {_} _ _ _ => rfl

theorem agree_mono (h : translationLifts₁.Agree translationLifts₂ s) (p : r ≤ s) :
    translationLifts₁.Agree translationLifts₂ r :=
  fun t ht ht' {_} u a b => h t ht ht' u (a.trans (band_mono c i p)) (b.trans (band_mono c i p))

theorem band_compare (h : translationLifts₁.Agree translationLifts₂ r) (p : r ≤ s) (hδ : s+s ≤ δ)
    {t : ℝ} {f g : Y ⟶ part N (c.band i r)} (k : translationLifts₁.TranslatesOnBand t f g) :
    translationLifts₂.TranslatesOnBand t (f ≫ withinOpen N (band_mono c i p))
      (g ≫ withinOpen N (band_mono c i p)) := by
  intro hy
  have ht' := (c.small_translation i r t f.base g.base (translationLifts₁.band_base k)).trans_le
    ((add_le_add p p).trans hδ)
  obtain ⟨ht,u,a,b⟩ := k hy
  refine ⟨ht',u,?_,?_⟩
  · rw [Category.assoc,withinOpen_enter,a]
  · have hu := h t ht ht' u
      (by rw [a]; rintro _ ⟨x,rfl⟩; exact (f.base x).property)
      (by rw [b]; rintro _ ⟨x,rfl⟩; exact (g.base x).property)
    rw [← hu,b,Category.assoc,withinOpen_enter]

end TimeTranslationLifts
end Wormholes.Source.SmoothStack
