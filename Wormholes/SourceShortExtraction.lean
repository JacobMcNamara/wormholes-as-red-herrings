module

public import Wormholes.SourceTranslationData
public import Wormholes.SourceReglueCylinders

/-!
# A common collar at the outgoing boundary

For each bordism there is an ε > 0 such that a cylinder C_B(β)
can be cut off at the outgoing boundary for every 0 < β < ε.
The bound ε may depend on the bordism.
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


open Set CollarRegions ComponentSelfBordisms

theorem removals {X : sources.GermRep} {a : BoundaryMaps unitaryStructure.forgetHermitian B X}
    {b : BoundaryMaps unitaryStructure.forgetHermitian D X}
    (h : BoundaryIdentifications a b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k : translations.Short D t, Nonempty ((shortCylinders k).Removals a b) := by
  obtain ⟨V,hV,hD,hA,hS⟩ := CollarRegions.separate (boundaryImage_compact a).isClosed
    (boundaryComponentImage_compact b) h.separate h.outgoingEmbedded.disjoint
  have he (i : D.Index) : frontier X.carrier = (boundaryImage a ∪ rest (boundaryComponentImage b) i) ∪
    boundaryComponentImage b i :=
    h.boundary.trans (expand i)
  have one (i : D.Index) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k : (translations.localAction (D.piece i)).action.Short t,
        Nonempty ((Slice.TranslationCollar.shortCylinder k).Removal (Z := X) (b i)
          (boundaryImage a ∪ rest (boundaryComponentImage b) i) (V i)) :=
    Slice.TranslationCollar.removable (translations.localAction (D.piece i)) (b i) (h.outgoingEmbedded.inj i)
      (h.outgoing i)
      (hV i) (hD i) (hA i) h.compact (he i)
  filter_upwards [eventually_all.mpr one] with t ht
  intro k
  exact ⟨⟨h,V,fun i => subset_union_left.trans (hA i),hS,fun i => (ht i (k i)).some⟩⟩

theorem extraction [LocallyCompactSpace ModelSpace] (f : unitaryStructure.Bordism B D) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k : translations.Short D t,
      ∃ g : unitaryStructure.Bordism B D, (gluingAction (reversesArrow)).compose (shortArrow k) g = f := by
  obtain ⟨X,a,b,hf,h⟩ := exists_boundaryIdentifications (reversesArrow) f
  filter_upwards [translations.removals h] with t ht
  exact fun k => (ht k).some.factor (reversesArrow) hf

end UnitaryStructure.Translations
end Wormholes.Source.SmoothStack
