module

public import Wormholes.FormalConjugateMonoidal
public import Wormholes.FormalConjugateKetAssoc
public import Wormholes.FormalConjugateKetPair

/-! # The ket identities for formal conjugates -/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.ConjugationConvention.FormalBoundary

open TracePairingData

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

/-- Naturality and compatibility of the ket bordism with disjoint union survive the change to
formal conjugates and their specified comparison identifications. -/
def ketLaws (conjugation₂ : ConjugationConvention boundaryGeometry) (hc : Coherent boundaryGeometry) :
    (laws conjugation₂ hc).KetLaws where
  iso {X Y} := conjugateIso conjugation₂ (X := X) (Y := Y)
  assoc X Y Z := ketBordism_assoc conjugation₂ X Y Z
  post {X Y Z} u f := ketBordism_post conjugation₂ (X := X) (Y := Y) (V := Z) u f
  pre {X Y Z} u f := ketBordism_pre conjugation₂ (X := X) (Y := Y) (V := Z) u f
  pair {X Y D F} f g := ketBordism_pair conjugation₂ (X := X) (Y := Y) (D := D) (F := F) f g

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
