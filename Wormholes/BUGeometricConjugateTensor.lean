module

public import Wormholes.BUConjugationTensorFromKets
public import Wormholes.BordismIdentities

/-!
# The isomorphism Ȳ ⊗ X̄ ≅ overline{X ⊗ Y} from bordisms

For the given bordism category, apply the identity for |N ⊔ M⟩_Bord
to identify the isomorphism from rigidity with that from conjugation
of spatial manifolds. We also give the version with X̄ first.
-/

@[expose] public noncomputable section

open CategoryTheory
open Wormholes.TracePairingData Wormholes.TracePairingData.CBU

namespace Wormholes.Bordisms.BordismIdentities

universe w u v r a i

set_option maxHeartbeats 23000

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  [TopologicalSpace Closed] {ht : cylinders.Thermal} {conjugation : Conjugation cylinders}
  {boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (L : BordismIdentities boundaryGeometry)
    {partitionFunction : PartitionFunction bordisms.reflection}

local notation "symmetricLaws" => L.diagrams.laws
local notation "𝔉" => L.diagrams.laws.toGluingIdentities.presentation.traceFolds

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap CBU.dagger barMap

theorem finiteBarTensor_eq {X Y : CBU.{w} bordisms.tracePairingData partitionFunction 𝔉}
    (hx : IsFiniteDimensional (cylinders.collars ht) X) (hy : IsFiniteDimensional (cylinders.collars ht) Y) :
    (finiteBarTensor symmetricLaws boundaryGeometry hx hy).hom =
      (barTensorRevIso symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry L.conjugation.conjugateTensorAfterSwap
        (fun f g => L.conjugation.conjugateTensorAfterSwap_natural f g) X Y).hom :=
  finiteBarTensor_of_ketLaws symmetricLaws boundaryGeometry L.conjugation L.ketLaws hx hy

theorem finiteOrderedBar_eq (X Y : CBUfd.{w} (cylinders.collars ht) partitionFunction 𝔉) :
    letI : MonoidalCategory (CBUfd.{w} (cylinders.collars ht) partitionFunction 𝔉) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction) (traceFolds := 𝔉)
    (Functor.LaxMonoidal.μ (finiteOrderedBar symmetricLaws boundaryGeometry) X Y).hom =
      (barTensorIso symmetricLaws boundaryGeometry.unitorLaws L.conjugation.conjugationTensorator (fun f g =>
        L.conjugation.monoidal f g) X.obj Y.obj).hom :=
  finiteOrderedBar_of_ketLaws symmetricLaws boundaryGeometry L.conjugation L.ketLaws X Y

end Wormholes.Bordisms.BordismIdentities
