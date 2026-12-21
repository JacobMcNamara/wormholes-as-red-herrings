module

public import Wormholes.GeometricCylinderContractions
public import Wormholes.PartialDualityDisjointUnion
public import Wormholes.GeometricExchange
public import Wormholes.GeometricTrace

/-!
# Identities for gluing 𝓧-bordisms and contracting cylinders

These lemmas apply to an abstract bordism category. The equations
for partial duality, the Hermitian structure, the two traces and
the contractions of positive cylinders imply the identities used
in reconstruction. For 𝓧-bordisms all these identities are proved
before the argument about Hilbert spaces begins.
-/

@[expose] public noncomputable section

namespace Wormholes

universe u v r a i h h'
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]

open TracePairingData
namespace Bordisms
variable {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  [TopologicalSpace Closed] {ht : cylinders.Thermal} {conjugationData : Conjugation cylinders}
  {boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugationData)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

/-- The field `twice` accounts for the twist in (A.32). In the
Pin⁺ convention the isomorphism after exchanging the outputs of
a ket is θ_A and the composite in `twice` is θ_A² = id_A, with
codomain Ā̄. The two occurrences of θ have different origins. -/
structure BordismIdentities (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) where
  /-- The Hermitian structures ρ_A and their formulas for N†
  and |N⟩_Bord, (3.17) and (3.31). -/
  hermitianStructure : HermitianStructure boundaryGeometry
  twice : ∀ A, boundaryOps.double A = boundaryOps.comp (hermitianStructure.inverseDualCompRho A)
    (boundaryOps.twist A)
  conjugation : boundaryGeometry.ConjugationLaws conjugationData.conj
  composition : ∀ {A} (f g : bordisms.Hom A A), conjugationData.conj (bordisms.comp f g) =
    bordisms.comp (conjugationData.conj f) (conjugationData.conj g)
  ketLaws : conjugation.KetLaws
  closure : boundaryOps.Supertrace
  cross : closure.CrossJoining
  cylinderContractions : CylinderContractions boundaryGeometry

namespace BordismIdentities
variable (L : BordismIdentities boundaryGeometry)

include L

/-- Derive the contraction and trace formulas from gluing and
the identities for positive cylinders. -/
theorem diagrams : Diagrams boundaryGeometry :=
  (L.cylinderContractions.contractions L.conjugation L.composition (L.hermitianStructure.exchange
    L.twice)).diagramsOfConjugation
    L.conjugation (boundaryGeometry.traceLaw_of_supertrace L.closure L.cross)
    (L.conjugation.dualityOnCylinderPairs L.ketLaws)

end BordismIdentities

end Bordisms
end Wormholes
