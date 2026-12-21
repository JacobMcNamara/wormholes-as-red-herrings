module

public import Wormholes.TannakaEquivalence
public import Wormholes.BUCategoryTensor
public import Wormholes.BoundaryGeometry
public import WStar.TransportLaws

/-!
# The transported symmetric W*-tensor structure in concrete reconstruction

Transport the completed disjoint union to representations of the full
unitary symmetry group. Both directions of the equivalence are normal
linear dagger functors, braided with unitary tensorators and related by
monoidal unitary comparison isomorphisms. All instances are local to
the chosen realization, extension, and boundary data.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TauCeti SuperHilbert

namespace Wormholes.TracePairingData

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps kets}

open scoped CBU

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000

theorem CBU.unitaryCoherence {traceFolds : bordisms.TraceFolds} (symmetricLaws : boundaryOps.SymmetricLaws)
    (boundaryGeometry : boundaryOps.BoundaryGeometry) :
    letI : MonoidalCategory (CBU.{h} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    letI : SymmetricCategory (CBU.{h} bordisms partitionFunction traceFolds) :=
      symmetric symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    WStar.UnitaryCoherence (CBU.{h} bordisms partitionFunction traceFolds) :=
  letI : MonoidalCategory (CBU.{h} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI : SymmetricCategory (CBU.{h} bordisms partitionFunction traceFolds) :=
    symmetric symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  { left := fun X => ((insertL symmetricLaws boundaryGeometry.unitorLaws X).isUnitary_hom_iff.mpr
      (insertL_unitary symmetricLaws boundaryGeometry.unitorLaws X).symm).dagger
    right := fun X => ((insertR symmetricLaws boundaryGeometry.unitorLaws X).isUnitary_hom_iff.mpr
      (insertR_unitary symmetricLaws boundaryGeometry.unitorLaws X).symm).dagger
    assoc := fun X Y V => (tensorAssoc symmetricLaws X Y V).isUnitary_hom_iff.mpr
      (tensorAssoc_unitary symmetricLaws X Y V).symm
    braid := fun X Y => (tensorSwap symmetricLaws X Y).isUnitary_hom_iff.mpr
      (tensorSwap_unitary symmetricLaws X Y).symm }

namespace Realization

variable {identities : AnalyticData kets} {𝒵 : Realization.{h} identities partitionFunction}
  (J : 𝒵.symmetryExtension)
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)

@[instance_reducible]
def repMonoidal : MonoidalCategory (UnitaryRep.{h} 𝒵.Aut) :=
  letI : MonoidalCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
    CBU.monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  Monoidal.transport (repEquivalence J)

@[instance_reducible]
def repSymmetric : letI := repMonoidal J symmetricLaws boundaryGeometry; SymmetricCategory (UnitaryRep.{h} 𝒵.Aut) :=
  letI : MonoidalCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
    CBU.monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI : SymmetricCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
    CBU.symmetric symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  WStar.UnitaryTransport.symmetric (repEquivalence J)

@[instance_reducible]
def repBraided :
    letI : MonoidalCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
      CBU.monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    letI : SymmetricCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
      CBU.symmetric symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    letI := repMonoidal J symmetricLaws boundaryGeometry
    letI := repSymmetric J symmetricLaws boundaryGeometry
    (repEquivalence J).functor.Braided :=
  letI : MonoidalCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
    CBU.monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI : SymmetricCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
    CBU.symmetric symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  WStar.UnitaryTransport.forward (repEquivalence J)

@[instance_reducible]
def repBraidedInverse :
    letI : MonoidalCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
      CBU.monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    letI : SymmetricCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
      CBU.symmetric symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    letI := repMonoidal J symmetricLaws boundaryGeometry
    letI := repSymmetric J symmetricLaws boundaryGeometry
    (repEquivalence J).inverse.Braided :=
  letI : MonoidalCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
    CBU.monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI : SymmetricCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
    CBU.symmetric symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  WStar.UnitaryTransport.backward (repEquivalence J)

theorem repPreadditive :
    letI := repMonoidal J symmetricLaws boundaryGeometry
    MonoidalPreadditive (UnitaryRep.{h} 𝒵.Aut) :=
  letI : MonoidalCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
    CBU.monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI : MonoidalPreadditive (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
    CBU.monoidalPreadditive symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  WStar.UnitaryTransport.preadditive (repEquivalence J)

theorem repLinear :
    letI := repMonoidal J symmetricLaws boundaryGeometry
    letI := repPreadditive J symmetricLaws boundaryGeometry
    MonoidalLinear ℂ (UnitaryRep.{h} 𝒵.Aut) :=
  letI : MonoidalCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
    CBU.monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI : MonoidalPreadditive (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
    CBU.monoidalPreadditive symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI : MonoidalLinear ℂ (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
    CBU.monoidalLinear symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  WStar.UnitaryTransport.linear (repEquivalence J)

theorem repTensorAction :
    letI := repMonoidal J symmetricLaws boundaryGeometry
    (UnitaryRep.presentation.{h} 𝒵.Aut).TensorAction :=
  letI : MonoidalCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
    CBU.monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  WStar.UnitaryTransport.tensorAction (repEquivalence J) (liftToRep_normal J)
    (CBU.tensorAction symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws)

/-- The transported constraints are unitary, the unit and counit
are monoidal, and the two braided functors have the explicit unitary
structure maps of transport. -/
theorem repTensorLaws :
    letI : MonoidalCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
      CBU.monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    letI : SymmetricCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
      CBU.symmetric symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    WStar.UnitaryTransport.Laws (repEquivalence J) :=
  letI : MonoidalCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
    CBU.monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI : SymmetricCategory (CBU.{h} bordisms partitionFunction identities.traceFolds) :=
    CBU.symmetric symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  WStar.UnitaryTransport.laws (repEquivalence J)
    (CBU.tensorAction.{h} (partitionFunction := partitionFunction) (traceFolds := identities.traceFolds) symmetricLaws
      boundaryGeometry.carrier boundaryGeometry.unitorLaws)
    (CBU.unitaryCoherence.{h} (partitionFunction := partitionFunction) (traceFolds :=
      identities.traceFolds) symmetricLaws boundaryGeometry)
    (repUnit_unitary J) (repCounit_unitary J)

end Realization
end Wormholes.TracePairingData
