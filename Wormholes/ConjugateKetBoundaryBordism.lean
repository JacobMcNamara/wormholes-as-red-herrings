module

public import Wormholes.ConjugateKetBoundary
public import Wormholes.BordismSewing

/-!
# Naturality of C ⊔ X̄ ≅ (X ⊔ C̄)̄ on bordisms

The naturality needed for partial composition follows from the
monoidal structure of conjugation.
-/

@[expose] public noncomputable section

namespace Wormholes

universe u v r a i
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]

open TracePairingData

namespace Bordisms
variable {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  [TopologicalSpace Closed] {ht : cylinders.Thermal} {conjugation : Conjugation cylinders}
  {boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugation)} {boundaryGeometry :
    boundaryOps.BoundaryGeometry.{a}}

/-- The isomorphism in `KetBoundaryIsos` is natural in both variables. -/
theorem Contractions.conjugateKetBoundaryNatural (c : Contractions boundaryOps)
    (h : boundaryGeometry.ConjugationLaws conjugation.conj) :
    boundaryGeometry.ketBoundaryIsos.ConjugateKetBoundaryNatural (c.gluing boundaryGeometry.action) :=
  BoundaryOps.BoundaryGeometry.ConjugationLaws.conjugateKetBoundaryNatural (gluing :=
    c.gluing boundaryGeometry.action) h

/-- Apply this naturality to the gluing identities for bordisms. -/
theorem Contractions.diagramsOfConjugation (c : Contractions boundaryOps)
    (h : boundaryGeometry.ConjugationLaws conjugation.conj) (trace : boundaryOps.TraceSwap)
    (dualityOnCylinders : ∀ A C D, boundaryGeometry.ketBoundaryIsos.DualityOnCylinderPairs A C D) :
      Diagrams boundaryGeometry where
  toContractions := c
  conjugateKetBoundaryNatural := c.conjugateKetBoundaryNatural h
  trace := trace
  dualityOnCylinders := dualityOnCylinders

end Bordisms
end Wormholes
