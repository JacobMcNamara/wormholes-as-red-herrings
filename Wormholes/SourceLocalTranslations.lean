module

public import Wormholes.SourceTimeChart
public import Wormholes.SourceOverlap

/-!
# A local action of time translations on the 𝓧-structure

In a neighborhood of time zero in ℝ × B, translate the point map
of an 𝓧-preserving local diffeomorphism by t. On the common
domain this determines a unique translated morphism. We record
this as `Translates t a b` for maps a, b from a test 𝓧-manifold Y to
the neighborhood, together with compatibility with restriction,
zero and addition. See `TimeTranslationLifts` for the description on overlaps.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {M : Spacetime.{u} smoothModel}
  {c : M.ProductTimeCoordinate SpatialFactor} {N : sources.XManifold} {i : N.base ⟶ M}

structure TranslationRelation (c : M.ProductTimeCoordinate SpatialFactor) (N : sources.XManifold)
    (i : N.base ⟶ M) where
  /-- For maps a, b : Y ⟶ N, b is obtained from a by time translation
  by t on their common domain. This includes the identification
  of 𝓧-structures. -/
  Translates : ∀ {Y : sources.XManifold}, ℝ → (Y ⟶ N) → (Y ⟶ N) → Prop
  base : ∀ {Y : sources.XManifold} {t : ℝ} {a b : Y ⟶ N}, Translates t a b →
    a.base ≫ i ≫ c.timeTranslation t = b.base ≫ i
  lift : ∀ {Y : sources.XManifold} (t : ℝ) (a : Y ⟶ N) (q : Y.base ⟶ N.base),
    a.base ≫ i ≫ c.timeTranslation t = q ≫ i → ∃! b : Y ⟶ N, b.base = q ∧ Translates t a b
  zero : ∀ {Y : sources.XManifold} (a : Y ⟶ N), Translates 0 a a
  add : ∀ {Y : sources.XManifold} {s t : ℝ} {a b d : Y ⟶ N},
    Translates s a b → Translates t b d → Translates (s+t) a d
  pre : ∀ {Y Z : sources.XManifold} {t : ℝ} {a b : Y ⟶ N}, Translates t a b →
    ∀ g : Z ⟶ Y, Translates t (g ≫ a) (g ≫ b)

namespace TranslationRelation
variable (translations : TranslationRelation (sources := sources) c N i)

/-- A change from the copy centered at s to the copy centered at t
uses translation by s-t in the original chart. -/
def overlap : Indexed.Overlap (F := sources.value) (c.translate i) (fun _ => N.fiber) where
  rel s t a b := translations.Translates (s-t) a b
  base := fun {_ s t a b} h => (c.overlap i s t a.base b.base).mpr (translations.base h)
  exists_lift s t a q h := translations.lift (s-t) a q ((c.overlap i s t a.base q).mp h)
  refl s a := by rw [sub_self]; exact translations.zero a
  trans := by
    intro Y s t u a b z h k
    have x := translations.add h k
    rw [sub_add_sub_cancel] at x
    exact x
  pre h g := translations.pre h g

theorem reverse {Y : sources.XManifold} {t : ℝ} {a b : Y ⟶ N} (h : translations.Translates t a b) :
    translations.Translates (-t) b a := by
  have h' : translations.overlap.rel t 0 a b := by
    change translations.Translates (t-0) a b
    rwa [sub_zero]
  have k : translations.Translates (0-t) b a := translations.overlap.symm h'
  rwa [zero_sub] at k

end TranslationRelation
end Wormholes.Source.SmoothStack

