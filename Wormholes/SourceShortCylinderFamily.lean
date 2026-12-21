module

public import Wormholes.SourceTranslationData
public import Wormholes.SourceKetRegion
public import Wormholes.SourceCylinderParametrization

/-!
# Varying the parameter of a short cylinder

Fix B and the chosen time translations in its germ of spacetime.
`ContinuousTranslations` is the continuity assumption at each
connected component. Finiteness gives one interval of parameters
0 < s < t on which every component lies in its chart and its final
boundary identification varies continuously.

For |C_B(s)⟩_Bord the outgoing boundary is B ⊔ B̄. The B component
is the final slice. For B̄, precompose the initial boundary identification
with ρ_B⁻¹ and partially dualize as in (3.31). These are the maps of
germs used to take the trace in `SourceThermalOverlap`.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial
open GermRep GermRep.Bordism Outward

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {boundaryModel : Set ModelSpace}


namespace UnitaryStructure.Translations

open Filter
open scoped Topology
variable {unitaryStructure : UnitaryStructure.{u,v,h,v',u',w} sources boundaryModel}
  {B D : unitaryStructure.Boundaries} {s t : ℝ} (translations : unitaryStructure.Translations)

local notation "reversesArrow" => unitaryStructure.reverses


open Set LocalTimeTranslations
variable {mapTopology : sources.XLocalDiffeomorphTopology}
local notation "forgetHermitian" => unitaryStructure.forgetHermitian

/-- For every connected spatial object, continuity of the local
translations near zero as 𝓧-preserving maps of germs into the
ambient 𝓧-manifold of its time chart. -/
def ContinuousTranslations (mapTopology : sources.XLocalDiffeomorphTopology) : Prop :=
  ∀ i, (translations.localAction i).action.ContinuousGerm mapTopology

/-- A common interval of short positive times on which the outgoing
identifications of all the components vary continuously. -/
structure ShortCylinderFamily (mapTopology : sources.XLocalDiffeomorphTopology)
    (B : unitaryStructure.Boundaries) (t : ℝ) : Prop where
  short : ∀ s : Ioo (0 : ℝ) t, translations.Short B s.val
  varies : ∀ i : B.Index, let a := translations.localAction (B.piece i)
    Continuous[inferInstance,mapTopology.onGerms a.zeroSlice a.source]
      (fun s => finish (short s i) ≫ sub a.source (subset_univ _))

variable {translations}

theorem ContinuousTranslations.shortCylinderFamily (h : translations.ContinuousTranslations mapTopology)
    (B : unitaryStructure.Boundaries) :
    ∃ t > 0, translations.ShortCylinderFamily mapTopology B t := by
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : B.Index, let a := translations.localAction (B.piece i)
      ∀ e : ∀ s : Ioo (0 : ℝ) t, a.action.Short s.val,
        Continuous[inferInstance,mapTopology.onGerms a.zeroSlice a.source]
          (fun s => finish (e s) ≫ sub a.source (subset_univ _)) :=
    eventually_all.mpr fun i => (h (B.piece i)).ends
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,k,l⟩ := (hp.and ((translations.small B).and h₁)).exists
  exact ⟨t,ht,fun s => k.mono s.property.1 s.property.2.le,fun i => l i _⟩

abbrev ends (unitaryStructure : UnitaryStructure.{u,v,h,v',u',w} sources boundaryModel)
    (B : unitaryStructure.Boundaries) :=
  B.sum (unitaryStructure.conjugate B)

namespace ShortCylinderFamily

variable (h : translations.ShortCylinderFamily mapTopology B t)

/-- The family of compact strips in fixed ambient 𝓧-manifolds.
One overlap map is translation by s and the other is inclusion. -/
def regionFamily : RegionFamily mapTopology (Ioo 0 t) (boundaryComponents (forgetHermitian) (ends unitaryStructure B)) where
  Index := B.Index
  ambient i := (translations.localAction (B.piece i)).source
  region i s := ((translations.localAction (B.piece i)).action.cylinderRegion s.val).carrier
  parametrization i := by
    let _ := isCompact_iff_compactSpace.mp ((forgetHermitian).obj (B.piece i)).compact
    exact continuous_cylinderRegion_parametrization (translations :=
      (translations.localAction (B.piece i)).action) (fun s => h.short s i)
  parts s := (shortCylinders (h.short s)).parts
  piece := Sum.elim id id
  overlap j := (translations.localAction (B.piece (Sum.elim id id j))).zeroSlice
  change j := by
    cases j with
    | inl i => exact (translations.localAction (B.piece i)).identifyZeroSlice
    | inr i =>
      exact rhoInvGerm (sliceFunctor := forgetHermitian) unitaryStructure.forgetArrowOfTime (B.piece i) ≪≫
        (translations.localAction (B.piece i)).identifyZeroSlice
  boundaryMaps j s := by
    cases j with
    | inl i => exact finish (h.short s i)
    | inr i => exact start (h.short s i)
  varies j := by
    cases j with
    | inl i => exact h.varies i
    | inr i => exact continuous_start (fun s => h.short s i) mapTopology


abbrev intervals (s : Ioo (0 : ℝ) t) := shortCylinders (h.short s)

theorem map_eq (s : Ioo (0 : ℝ) t) :
    h.regionFamily.map s = ketBoundaryMaps unitaryStructure.forgetArrowOfTime ((h.intervals s).incomingMap
      (h.intervals s).parts)
      ((h.intervals s).outgoingMap (h.intervals s).parts) := by
  funext j
  cases j with
  | inl i => exact (Category.assoc _ _ _).symm
  | inr i =>
    let a := h.intervals s
    let e := rhoInvGerm (sliceFunctor := unitaryStructure.forgetHermitian) unitaryStructure.forgetArrowOfTime
      (B.piece i)
    let f := (translations.localAction (B.piece i)).identifyZeroSlice
    change (e ≪≫ f).hom ≫ start (h.short s i) ≫ a.parts.leg i =
      unitaryStructure.forgetArrowOfTime.pullRhoInv B _ (a.incomingMap a.parts) i
    erw [pullRhoInv_component unitaryStructure.forgetArrowOfTime (a.incomingMap a.parts)
      i,Iso.trans_hom,Category.assoc]
    exact congrArg (e.hom ≫ ·) (Category.assoc _ _ _).symm

def filling (s : Ioo (0 : ℝ) t) : Filling (forgetHermitian) (ends unitaryStructure B) where
  region := (h.regionFamily.parts s).apex
  boundaryMaps := h.regionFamily.map s
  outward := by
    erw [h.map_eq]
    exact outgoing_ketBordism (reversesArrow) ((h.intervals s).rep (reversesArrow))

theorem parametrizesBoundary (boundaryUnion : BoundaryUnion (boundaryComponents (forgetHermitian)
    (ends unitaryStructure B))) : h.regionFamily.ParametrizesBoundary boundaryUnion := by
  refine ⟨fun s => boundaryUnion.injective_desc (h.regionFamily.map s) (h.filling s).outward.embedded.inj
    (h.filling s).outward.embedded.disjoint,?_⟩
  intro s
  exact (boundaryUnion.image_desc (h.regionFamily.map s)).trans (h.filling s).outward.boundary.symm

theorem represents (s : Ioo (0 : ℝ) t) :
    (h.filling s).Represents unitaryStructure.forgetArrowOfTime (ketBordism unitaryStructure.data B B
      (shortArrow (h.short s))) := by
  unfold Filling.Represents
  change RepresentsBordism unitaryStructure.forgetArrowOfTime _ (blank (forgetHermitian) (h.regionFamily.parts s).apex)
    (h.regionFamily.map s)
  erw [h.map_eq]
  exact ((h.intervals s).rep (reversesArrow)).ket

end ShortCylinderFamily

end UnitaryStructure.Translations
end Wormholes.Source.SmoothStack
