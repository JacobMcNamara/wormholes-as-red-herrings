module

public import Wormholes.SourceShortConjugate
public import Wormholes.SourceShortDagger
public import Wormholes.SourceShortExtraction
public import Wormholes.SourcePositiveProduct

/-!
# Constructing C_B(t) for every t > 0, (3.22)

Divide the parameter by two until all components fit in their
chosen time charts. Compose copies of the short cylinder by gluing
and use the short addition law to prove independence of the number
of subdivisions. This gives the semigroup law at positive times.

The local reflection equation gives C_B(t)† = C_B(t). Subdivision
at t/2 expresses it as a bordism followed by its dagger. Finally a
short cylinder can be cut from the outgoing boundary of any bordism
(compare the factorization in Appendix B).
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


variable [LocallyCompactSpace ModelSpace]
local notation "𝒞" => unitaryStructure.category.bordisms


def product (B : unitaryStructure.Boundaries) : LocalProduct (unitaryStructure.Bordism B B) where
  mul := (𝒞).comp
  assoc := (𝒞).assoc
  valid := translations.Short B
  small := translations.small B
  mono := fun h hp he => Short.mono h hp he
  part _ := shortArrow
  append := short_append

/-- The bordism C_B(t) obtained by finitely many gluings for t > 0. -/
def atTime (B : unitaryStructure.Boundaries) (t : ℝ) (ht : 0 < t) : unitaryStructure.Bordism B B :=
  (translations.product B).value t ht

theorem atTime_short (ht : 0 < t) (h : translations.Short B t) :
    translations.atTime B t ht = shortArrow h := (translations.product B).agrees ht h

theorem append (B : unitaryStructure.Boundaries) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    translations.atTime B (s+t) (add_pos hs ht) =
      (𝒞).comp (translations.atTime B s hs) (translations.atTime B t ht) :=
  (translations.product B).add hs ht

theorem halves (B : unitaryStructure.Boundaries) (ht : 0 < t) :
    translations.atTime B t ht = (𝒞).comp (translations.atTime B (t/2) (half_pos ht))
      (translations.atTime B (t/2) (half_pos ht)) :=
  (translations.product B).double ht

theorem reflect (B : unitaryStructure.Boundaries) (t : ℝ) (ht : 0 < t) :
    (𝒞).dag (translations.atTime B t ht) = translations.atTime B t ht := by
  apply (translations.product B).of_local (fun _ x => (𝒞).dag x = x) _ _ ht
  · exact translations.self_adjoint B
  · intro v _ x e
    change (𝒞).dag ((𝒞).comp x x) = (𝒞).comp x x
    erw [(𝒞).reverse x x,e]

theorem positive (B : unitaryStructure.Boundaries) (t : ℝ) (ht : 0 < t) :
    ∃ f : unitaryStructure.Bordism B B, translations.atTime B t ht = (𝒞).comp ((𝒞).dag f) f := by
  refine ⟨translations.atTime B _ (half_pos ht),?_⟩
  rw [translations.reflect]
  exact translations.halves B ht

theorem factor (f : unitaryStructure.Bordism B D) : ∃ (t : ℝ) (ht : 0 < t),
    ∃ g : unitaryStructure.Bordism B D, (𝒞).comp (translations.atTime D t ht) g = f := by
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h,k⟩ := (hp.and ((translations.small D).and (translations.extraction f))).exists
  refine ⟨t,ht,?_⟩
  rw [translations.atTime_short ht h]
  exact k h

end UnitaryStructure.Translations
end Wormholes.Source.SmoothStack
