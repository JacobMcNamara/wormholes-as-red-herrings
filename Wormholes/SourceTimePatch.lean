module

public import Wormholes.GermCoverAtlas
public import Wormholes.SourceTimeOverlap

/-!
# Coordinates near the initial slice (§3.2.1)

The spatial coordinate takes values in P. The open image of the
chart contains {0} × P. Translation by t is defined at (r,x) exactly
when both (r,x) and (r+t,x) lie in this image. The domain is open.
The coordinate map is an open embedding of topological spaces.
`TimeCoordinate.Smooth` asks for a smooth local diffeomorphism on
the overlap for each fixed t. It imposes no joint smoothness in t.
SourceTimeAction includes the identification of 𝓧-structures.
Continuity in t for the induced maps of germs is a separate condition
(`ContinuousGerm`).
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open CategoryTheory TopologicalSpace Topology Set
open scoped Manifold ContDiff

universe u v h
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {U : Spacetime.{u} smoothModel} {SpatialFactor : Type u} [TopologicalSpace SpatialFactor]

structure TimeCoordinate (U : Spacetime.{u} smoothModel) (SpatialFactor : Type u)
    [TopologicalSpace SpatialFactor] where
  coord : U.space → ℝ × SpatialFactor
  embedding : IsOpenEmbedding coord
  cover : Cylinder.zero SpatialFactor ⊆ range coord

namespace TimeCoordinate

variable (timeCoordinate : TimeCoordinate U SpatialFactor)

def translate (t : ℝ) (x : U.space) : ℝ × SpatialFactor := (t + (timeCoordinate.coord x).1,
    (timeCoordinate.coord x).2)

theorem open_translate (t : ℝ) : IsOpenEmbedding (timeCoordinate.translate t) :=
  ((Homeomorph.addLeft t).prodCongr (Homeomorph.refl SpatialFactor)).isOpenEmbedding.comp
    timeCoordinate.embedding

theorem translate_cover (x : ℝ × SpatialFactor) : ∃ t, x ∈ range (timeCoordinate.translate t) := by
  obtain ⟨y,hy⟩ := timeCoordinate.cover (show (0,x.2) ∈ Cylinder.zero SpatialFactor from rfl)
  exact ⟨x.1,y,by simp [translate,hy]⟩

theorem translate_sub (a b : ℝ) (x y : U.space) :
    timeCoordinate.translate a x = timeCoordinate.translate b y ↔ timeCoordinate.translate (a-b) x =
      timeCoordinate.coord y := by
  rw [Prod.ext_iff, Prod.ext_iff]
  simp only [translate]
  constructor
  · rintro ⟨h, k⟩
    exact ⟨by linarith, k⟩
  · rintro ⟨h, k⟩
    exact ⟨by linarith, k⟩

def domain (t : ℝ) : Opens U.space :=
  ⟨timeCoordinate.translate t ⁻¹' range timeCoordinate.coord, timeCoordinate.embedding.isOpen_range.preimage
    (timeCoordinate.open_translate t).continuous⟩

def Smooth : Prop := ∀ t, ∃ f : U.openPart (timeCoordinate.domain t) ⟶ U,
  ∀ x : timeCoordinate.domain t, timeCoordinate.coord (f x) = timeCoordinate.translate t x.val

variable [Nonempty U.space]

def patch (t : ℝ) : OpenPartialHomeomorph U.space (ℝ × SpatialFactor) :=
  (timeCoordinate.open_translate t).toOpenPartialHomeomorph _

theorem patch_cover (x : ℝ × SpatialFactor) : ∃ t, x ∈ (timeCoordinate.patch t).target := by
  simpa only [patch, IsOpenEmbedding.toOpenPartialHomeomorph_target] using timeCoordinate.translate_cover x

theorem overlap (h : timeCoordinate.Smooth) (a b : ℝ) :
    ContMDiffOn smoothModel smoothModel ∞ ((timeCoordinate.patch a).trans (timeCoordinate.patch b).symm)
      ((timeCoordinate.patch a).trans (timeCoordinate.patch b).symm).source := by
  obtain ⟨f, hf⟩ := h (a-b)
  intro x hx
  have hx' : timeCoordinate.translate a x ∈ range (timeCoordinate.translate b) := by
    have : timeCoordinate.patch a x ∈ (timeCoordinate.patch b).target := hx.2
    rwa [patch, IsOpenEmbedding.toOpenPartialHomeomorph_target] at this
  have hd : x ∈ timeCoordinate.domain (a-b) := by
    obtain ⟨y,hy⟩ := hx'
    exact ⟨y, ((timeCoordinate.translate_sub a b x y).mp hy.symm).symm⟩
  have he (y : timeCoordinate.domain (a-b)) :
      ((timeCoordinate.patch a).trans (timeCoordinate.patch b).symm) (U.incl _ y) = f y := by
    change (timeCoordinate.patch b).symm (timeCoordinate.translate a y.val) = f y
    rw [(timeCoordinate.translate_sub a b y.val (f y)).mpr (hf y).symm]
    exact (timeCoordinate.open_translate b).toOpenPartialHomeomorph_left_inv _
  exact (CoverAtlas.etale_of_lift smoothModel ((U.incl _).etale ⟨x, hd⟩)
    f.etale he).contMDiffAt.contMDiffWithinAt

variable [T2Space SpatialFactor] [SecondCountableTopology SpatialFactor] (h : timeCoordinate.Smooth)

def total : Spacetime.{u} smoothModel where
  space := ℝ × SpatialFactor
  charts := CoverAtlas.charts ModelSpace timeCoordinate.patch timeCoordinate.patch_cover
  manifold := CoverAtlas.manifold timeCoordinate.patch timeCoordinate.patch_cover smoothModel
    (timeCoordinate.overlap h)

def leg (a : ℝ) : U ⟶ timeCoordinate.total h where
  toFun := timeCoordinate.translate a
  etale x := by
    let _ := CoverAtlas.charts ModelSpace timeCoordinate.patch timeCoordinate.patch_cover
    exact (CoverAtlas.patch timeCoordinate.patch timeCoordinate.patch_cover smoothModel
      (timeCoordinate.overlap h) a).isLocalDiffeomorphAt smoothModel smoothModel ∞ (show x ∈
        (timeCoordinate.patch a).source from mem_univ x)

def timeTranslation (t : ℝ) : timeCoordinate.total h ⟶ timeCoordinate.total h where
  toFun x := (t + x.1, x.2)
  etale := by
    intro x
    obtain ⟨a,y,hy⟩ := timeCoordinate.translate_cover x
    change timeCoordinate.leg h a y = x at hy
    rw [← hy]
    exact CoverAtlas.etale_of_lift smoothModel ((timeCoordinate.leg h a).etale y)
      (timeCoordinate.leg h (t+a)).etale
      fun z => Prod.ext (add_assoc t a (timeCoordinate.coord z).1).symm rfl

def chart : (timeCoordinate.total h).ProductTimeCoordinate SpatialFactor where
  coordinates := Homeomorph.refl _
  timeTranslation := timeCoordinate.timeTranslation h
  coord _ _ := rfl

def incl : U ⟶ timeCoordinate.total h where
  toFun := timeCoordinate.coord
  etale := by
    have he : timeCoordinate.coord = timeCoordinate.translate 0 := by funext x; simp [translate]
    change IsLocalDiffeomorph smoothModel smoothModel ∞ (show U.space →
      (timeCoordinate.total h).space from timeCoordinate.coord)
    rw [he]
    exact (timeCoordinate.leg h 0).etale

theorem domain_eq (t : ℝ) : (timeCoordinate.chart h).domain (timeCoordinate.incl h) t =
    timeCoordinate.domain t := rfl

end TimeCoordinate
end Wormholes.Spatial.Germ.Spacetime
