module

public import Wormholes.SourceTimeOverlap
public import Wormholes.SourceGermChart
public import Wormholes.SourceLocalTranslations

/-!
# Lifting t ↦ t + s to the 𝓧-structure for |s| < ε

The domain is the overlap where t and t+s both belong to the time
chart. Each lift is an 𝓧-preserving local diffeomorphism. The
triangle law compares two successive translations with their
sum wherever all three lifts are defined.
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

open GermRep

structure TimeTranslationLifts (c : M.ProductTimeCoordinate SpatialFactor) (N : sources.XManifold)
    (i : N.base ⟶ M)
    (hi : Function.Injective i.toFun) (ε : ℝ) where
  translateOnOverlap : ∀ t : ℝ, |t| < ε → (part N (c.domain i t) ⟶ N)
  base : ∀ t ht, (translateOnOverlap t ht).base = c.translateOnOverlap i hi t
  comp : ∀ {s t : ℝ} (hs : |s| < ε) (ht : |t| < ε) (hst : |s+t| < ε)
    {Y : sources.XManifold} (a : Y ⟶ part N (c.domain i s)) (b : Y ⟶ part N (c.domain i t))
    (e : Y ⟶ part N (c.domain i (s+t))),
    a ≫ translateOnOverlap s hs = b ≫ enter N (c.domain i t) →
    a ≫ enter N (c.domain i s) = e ≫ enter N (c.domain i (s+t)) →
    b ≫ translateOnOverlap t ht = e ≫ translateOnOverlap (s+t) hst

namespace TimeTranslationLifts
variable {ε : ℝ} {hi : Function.Injective i.toFun}
  (translationLifts : TimeTranslationLifts (sources := sources) c N i hi ε) {Y : sources.XManifold}

def Related (t : ℝ) (ht : |t| < ε) (a b : Y ⟶ N) : Prop :=
  ∃ u : Y ⟶ part N (c.domain i t), u ≫ enter N (c.domain i t) = a ∧ u ≫ translationLifts.translateOnOverlap
    t ht = b

theorem related_base {t : ℝ} {ht : |t| < ε} {a b : Y ⟶ N} (e : translationLifts.Related t ht a b) :
    a.base ≫ i ≫ c.timeTranslation t = b.base ≫ i := by
  obtain ⟨u,rfl,rfl⟩ := e
  change (u.base ≫ N.base.incl _) ≫ i ≫ c.timeTranslation t = (u.base ≫
    (translationLifts.translateOnOverlap t ht).base) ≫ i
  erw [translationLifts.base, Category.assoc, Category.assoc, c.translateOnOverlap_base]
  rfl

theorem exists_related (t : ℝ) (ht : |t| < ε) (a : Y ⟶ N) (q : Y.base ⟶ N.base)
    (e : a.base ≫ i ≫ c.timeTranslation t = q ≫ i) :
    ∃! b : Y ⟶ N, b.base = q ∧ translationLifts.Related t ht a b := by
  obtain ⟨l,hl,k⟩ := c.factor i hi t a.base q e
  obtain ⟨u,⟨hu,p⟩,_⟩ := factor_base a (enter N (c.domain i t)) l hl
  refine ⟨u ≫ translationLifts.translateOnOverlap t ht,⟨?_,u,p,rfl⟩,?_⟩
  · change u.base ≫ (translationLifts.translateOnOverlap t ht).base = q
    rw [translationLifts.base,hu]
    exact k
  · rintro _ ⟨_,v,hv,rfl⟩
    rw [(cancel_mono (enter N _)).mp (hv.trans p.symm)]

theorem pre {t : ℝ} {ht : |t| < ε} {a b : Y ⟶ N} (e : translationLifts.Related t ht a b)
    {Z : sources.XManifold} (g : Z ⟶ Y) : translationLifts.Related t ht (g ≫ a) (g ≫ b) := by
  obtain ⟨u,rfl,rfl⟩ := e
  exact ⟨g ≫ u,Category.assoc _ _ _,Category.assoc _ _ _⟩

end TimeTranslationLifts
end Wormholes.Source.SmoothStack
