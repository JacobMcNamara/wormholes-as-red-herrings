module

public import WStar.HilbertPresheafComplete
public import Wormholes.BUYonedaNorm
public import Wormholes.BUYonedaEquivalence

/-!
# The W*-category of Hilbert presheaves on the atomic completion

The uniform norm is the supremum of the norms at the test objects.
With the transported preduals the Yoneda equivalence is normal in
both directions, each point evaluation is normal, and the presheaf
category is W*-Cauchy complete.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped Classical WStar.OppositeCategory

namespace Wormholes.TracePairingData.CBU

universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup)

namespace Overlap

set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 60000

open scoped WStar.Hilbert.Presheaf

attribute [local irreducible] pairing solution presentation

/-- The chosen preduals for natural transformations. -/
abbrev presheafPresentation :=
  WStar.Hilbert.Representation.presheafPresentation.{_,_,max v r t}
    (solution.{t} sectors cylinders) (detectsNorm.{max v r t} sectors cylinders)

include sectors cylinders in
theorem presheaf_complete :
    WStar.Hilbert.Presheaf.Complete.{max v r t,_,_,max v r t}
      (presentation.{max v r t} (bordisms := bordisms) (partitionFunction := partitionFunction)
        (traceFolds := traceFolds)) :=
  WStar.Hilbert.Representation.complete.{max v r t,_,_,max v r t}
    (solution.{t} sectors cylinders) (detectsNorm.{max v r t} sectors cylinders) isCauchyComplete

theorem normal_forward :
    presentation.Normal (presheafPresentation.{t} sectors cylinders)
      (equivalence.{t} sectors cylinders).functor :=
  WStar.Hilbert.Representation.normal_forward.{_,_,max v r t}
    (solution.{t} sectors cylinders) (detectsNorm.{max v r t} sectors cylinders)

theorem normal_inverse :
    (presheafPresentation.{t} sectors cylinders).Normal presentation (equivalence.{t} sectors
      cylinders).inverse :=
  WStar.Hilbert.Representation.normal_inverse.{_,_,max v r t}
    (solution.{t} sectors cylinders) (detectsNorm.{max v r t} sectors cylinders)

theorem normal_evaluate (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    (presheafPresentation.{t} sectors cylinders).Normal WStar.Hilbert.presentation
      (WStar.Hilbert.Presheaf.evaluate presentation X) :=
  WStar.Hilbert.Representation.normal_evaluate.{_,_,max v r t}
    (solution.{t} sectors cylinders) (detectsNorm.{max v r t} sectors cylinders) X

/-- Among linear dagger presheaves, normality is exactly unitary representability. -/
theorem normal_iff_representable
    (F : (CBU.{max v r t} bordisms partitionFunction traceFolds)ᵒᵖ ⥤ HilbertCat.{0,max v r t} ℂ)
    [F.Additive] [F.Linear ℂ] [F.PreservesDagger] :
    presentation.opposite.Normal WStar.Hilbert.presentation F ↔
      ∃ Y, ∃ e : against sectors cylinders Y ≅ F, e.inv = e.hom.dagger := by
  constructor
  · intro n
    exact ⟨representing.{t} sectors F, representable.{t} sectors cylinders F n⟩
  · rintro ⟨Y,e,_⟩
    exact (against_normal sectors cylinders Y).of_iso e

end Overlap
end Wormholes.TracePairingData.CBU
