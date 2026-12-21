module

public import Wormholes.SourceActionWindow

/-!
# Extending a comparison to compact time intervals around the slice
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial
open GermRep TopologicalSpace Set

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
namespace LocalTimeTranslations

variable {SpatialFactor : Type u} [TopologicalSpace SpatialFactor] {N : sources.XManifold} {timeCoordinate :
  N.base.TimeCoordinate SpatialFactor}
  {translations : LocalTimeTranslations (sources := sources) N timeCoordinate}
variable {P' : Type u} [TopologicalSpace P'] {N' : sources.XManifold} {c' : N'.base.TimeCoordinate P'}
  {translations' : LocalTimeTranslations (sources := sources) N' c'}
  [Nonempty N.base.space] [T2Space SpatialFactor] [SecondCountableTopology SpatialFactor]
  [Nonempty N'.base.space] [T2Space P'] [SecondCountableTopology P']
  {conjugation : sources.Conjugation} {σ : ℝ →+ ℝ}
local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)


namespace Window
variable {e : (germs sources).obj translations.zeroSlice ≅ conjugation.germBar.obj ((germs sources).obj
  translations'.zeroSlice)}
  (W : Window translations translations' conjugation σ e)
variable {D D' : Set ℝ} {t : ℝ}


/-- The whole indicated time set lies within the common chart. -/
def Covers (D : Set ℝ) : Prop := ∀ z : ℝ × SpatialFactor, z.1 ∈ D → z ∈ range W.coord

theorem covers_small [CompactSpace SpatialFactor] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε → W.Covers (Icc 0 t) := by
  have ho : IsOpen (range W.coord) :=
    (timeCoordinate.embedding.isOpenMap.comp W.restriction.arrow.base.etale.isOpenMap).isOpen_range
  obtain ⟨ε,hε,h⟩ := uniform_strip (p := fun z => z ∈ range W.coord)
    (fun x => ho.mem_nhds (W.zero_cover (show (0,x) ∈ Cylinder.zero SpatialFactor from rfl)))
  refine ⟨ε,hε,fun t _ he z hz => ?_⟩
  exact h z.1 ⟨(neg_neg_of_pos hε).trans_le hz.1,hz.2.trans_lt he⟩ z.2

abbrev sector (D : Set ℝ) := onSet W.representative.ambient {x | (W.coord x).1 ∈ D}

def prior (D : Set ℝ) : W.sector D ⟶ translations.sectionAt D := ⟨W.restriction.arrow,fun _ hx => hx⟩

def after (g : BijOn σ D D') : W.sector D ⟶ conjugation.barGermRep.obj (translations'.sectionAt D') :=
  ⟨W.toConjugate.arrow,by
    intro x hx
    change (W.target x).1 ∈ D'
    rw [W.coordinates]
    exact g.mapsTo hx⟩

theorem shrinks_prior (h : W.Covers D) : shrink sources (W.prior D) := by
  refine ⟨W.left.1,?_⟩
  intro y hy
  obtain ⟨x,hx⟩ := h (timeCoordinate.coord y) hy
  refine ⟨x,?_,timeCoordinate.embedding.injective hx⟩
  change (W.coord x).1 ∈ D
  rw [hx]
  exact hy

theorem shrinks_after (h : W.Covers D) (g : BijOn σ D D') (hi : Function.Injective σ) :
    shrink sources (W.after g) := by
  constructor
  · intro x y he
    have eq : W.target x = W.target y :=
      congrArg (fun z => c'.coord (eqToHom (conjugation.base N') z)) he
    rw [W.coordinates,W.coordinates,Prod.mk.injEq] at eq
    exact W.left.1 (timeCoordinate.embedding.injective (Prod.ext (hi eq.1) (W.spatialEquiv.injective eq.2)))
  · intro y hy
    let z := c'.coord (eqToHom (conjugation.base N') y)
    obtain ⟨u,hu,eu⟩ := g.surjOn (show z.1 ∈ D' from hy)
    obtain ⟨x,hx⟩ := h (u,W.spatialEquiv.symm z.2) hu
    refine ⟨x,?_,(conjugation.baseHomeo (translations'.sectionAt D')).injective (c'.embedding.injective ?_)⟩
    · change (W.coord x).1 ∈ D
      rw [hx]
      exact hu
    · change W.target x = z
      rw [W.coordinates,hx]
      simp [eu]

def iso (h : W.Covers D) (g : BijOn σ D D') (hi : Function.Injective σ) :
    germOf (translations.sectionAt D) ≅ conjugation.germBar.obj (germOf (translations'.sectionAt D')) :=
  (Localization.isoOfHom (germs sources) (shrink sources) _ (W.shrinks_prior h)).symm ≪≫
    Localization.isoOfHom (germs sources) (shrink sources) _ (W.shrinks_after h g hi)

theorem prior_iso (h : W.Covers D) (g : BijOn σ D D') (hi : Function.Injective σ) :
    (germFunctor).map (W.prior D) ≫ (W.iso h g hi).hom = (germFunctor).map (W.after g) :=
  (Localization.isoOfHom (germs sources) (shrink sources) _ (W.shrinks_prior h)).hom_inv_id_assoc _

end Window
end LocalTimeTranslations
end Wormholes.Source.SmoothStack
