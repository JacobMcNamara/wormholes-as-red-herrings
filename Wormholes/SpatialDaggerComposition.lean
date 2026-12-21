module

public import Wormholes.SpatialKetComposition
public import Wormholes.SpatialSupertraceComposition
public import Wormholes.SpatialOutwardConjugateDagger

/-!
# The dagger reverses composition

Conjugation preserves the pushout. Interchanging the two regions
and applying the Hermitian structures at their boundaries gives
(g ∘ f)† = f† ∘ g†.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_id pair_comp)
universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B X Y : Boundary.{w} Component} {T U : E}

variable {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}

universe i j
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {M N Q S : E}

open ComponentMaps

namespace Realization

variable {regionData : Realization boundaryFunctor componentFunctor} {forgetArrow :
  ForgetArrowOfTime hermitianData componentFunctor}
  {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
    (Boundary.map hermitianData.bar)}
local notation "adjointBordism" => dagger hermitianData hermitianLaws regionConjugation

namespace ClosedUnderGluing

variable (h : regionData.ClosedUnderGluing forgetArrow)

theorem transpose (he : TwistExtends boundaryFunctor hermitianData) (g : BordismIsoClass boundaryFunctor
    hermitianData B X) (f : BordismIsoClass boundaryFunctor hermitianData A B) :
    adjointBordism (bar hermitianData hermitianLaws regionConjugation (h.compose g f)) =
      h.compose (adjointBordism (bar hermitianData hermitianLaws regionConjugation f))
      (adjointBordism (bar hermitianData hermitianLaws regionConjugation g)) := by
  obtain ⟨M,N,a,y,c,d,p,hf,hg,hz⟩ := h.isComposite g f
  let r : BoundaryPushout (forgetArrow.pullRhoInv B N c) (forgetArrow.pullRhoInv B M y) := p.flip.replace (by
    intro T u v
    rw [forgetArrow.post_pullRhoInv, forgetArrow.post_pullRhoInv, (forgetArrow.pullRhoInv B T).injective.eq_iff])
  symm
  apply h.compose_eq_iff.mpr
  refine ⟨N,M,_,_,_,_,r,hg.transposed he,hf.transposed he,?_⟩
  have hh := hz.transposed (hermitianLaws := hermitianLaws) (regionConjugation := regionConjugation) he
  rw [← forgetArrow.post_pullRhoInv, ← forgetArrow.post_pullRhoInv] at hh
  exact hh

theorem reflection (he : TwistExtends boundaryFunctor hermitianData)
    (hb : ∀ {A B X} (g : BordismIsoClass boundaryFunctor hermitianData B X)
      (f : BordismIsoClass boundaryFunctor hermitianData A B),
      bar hermitianData hermitianLaws regionConjugation (h.compose g f) = h.compose (bar hermitianData
        hermitianLaws regionConjugation g) (bar hermitianData hermitianLaws regionConjugation f))
    (g : BordismIsoClass boundaryFunctor hermitianData B X) (f : BordismIsoClass boundaryFunctor hermitianData
      A B) :
    adjointBordism (h.compose g f) = h.compose (adjointBordism f) (adjointBordism g) := by
  have hh : bar hermitianData hermitianLaws regionConjugation (adjointBordism (h.compose g f)) =
    bar hermitianData hermitianLaws regionConjugation (h.compose (adjointBordism f) (adjointBordism g)) := by
    rw [hb (adjointBordism f), bar_dagger hermitianData hermitianLaws regionConjugation he,
      bar_dagger hermitianData hermitianLaws regionConjugation he, bar_dagger hermitianData hermitianLaws
      regionConjugation he,
      h.transpose he]
  exact eq_of_heq ((bar_bar_heq hermitianData hermitianLaws regionConjugation _).symm.trans
    ((heq_of_eq (congrArg (bar hermitianData hermitianLaws regionConjugation) hh)).trans (bar_bar_heq
      hermitianData hermitianLaws regionConjugation _)))

end ClosedUnderGluing

end Realization

end Wormholes.Spatial.Germ.Outward
