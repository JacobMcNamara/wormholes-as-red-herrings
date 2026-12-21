module

public import Wormholes.TannakaConcrete
public import SuperHilbert.UnitaryRepEquivalence
public import WStar.UnitaryPreimage
public import WStar.UnitaryRepPresentation

/-!
# The normal dagger equivalence with continuous unitary representations
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.Realization

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction) {A B C V : Obj}

set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000

open CategoryTheory TauCeti SuperHilbert
open scoped CBU CBUvN

variable {𝒵} (E : 𝒵.symmetryExtension)

/-- Lift the normal extension of the theory to the representation category
of its full group of unitary symmetries. -/
abbrev liftToRep : CBU.{h} bordisms partitionFunction identities.traceFolds ⥤ UnitaryRep.{h} 𝒵.Aut :=
  UnitaryRep.induced E.functor (completedAction E) (completedAction_natural E)
    (completedAction_continuous E)

theorem liftToRep_normal :
    CBU.presentation.Normal (UnitaryRep.presentation 𝒵.Aut) (liftToRep E) :=
  UnitaryRep.normal_induced E.functor _ _ _ E.normal

theorem liftToRep_preimage (Y : UnitaryRep.{h} 𝒵.Aut) :
    ∃ V : CBU.{h} bordisms partitionFunction identities.traceFolds, ∃ i : (liftToRep E).obj V ≅ Y, i.inv =
      TauCeti.dagger i.hom :=
  UnitaryRep.induced_unitary_preimage E.functor _ _ _
    (fun _ _ _ _ => completedAction_realizes E) Y

instance liftToRep_isEquivalence : (liftToRep E).IsEquivalence := by
  let := completedAction_faithful E
  exact UnitaryRep.induced_isEquivalence E.functor _ _ _ (completedAction_full E)
    (fun _ _ _ _ => completedAction_realizes E)

def repFullyFaithful := Functor.FullyFaithful.ofFullyFaithful (liftToRep E)

def repPreimage (Y : UnitaryRep.{h} 𝒵.Aut) := (liftToRep_preimage E Y).choose

def repComparison (Y : UnitaryRep.{h} 𝒵.Aut) :
    (liftToRep E).obj (repPreimage E Y) ≅ Y :=
  (liftToRep_preimage E Y).choose_spec.choose

theorem repComparison_unitary (Y : UnitaryRep.{h} 𝒵.Aut) :
    (repComparison E Y).inv = TauCeti.dagger (repComparison E Y).hom :=
  (liftToRep_preimage E Y).choose_spec.choose_spec

/-- Use unitary choices of preimages, so that the inverse also preserves
adjoints and the two comparison isomorphisms are unitary. -/
abbrev repEquivalence : CBU.{h} bordisms partitionFunction identities.traceFolds ≌ UnitaryRep.{h} 𝒵.Aut :=
  WStar.UnitaryPreimage.equivalence (repFullyFaithful E) (repPreimage E) (repComparison E)

instance repFunctor_additive : (repEquivalence E).functor.Additive :=
  inferInstanceAs (liftToRep E).Additive

instance repFunctor_linear : (repEquivalence E).functor.Linear ℂ :=
  inferInstanceAs ((liftToRep E).Linear ℂ)

instance repFunctor_dagger : (repEquivalence E).functor.PreservesDagger :=
  inferInstanceAs (liftToRep E).PreservesDagger

instance repInverse_dagger : (repEquivalence E).inverse.PreservesDagger :=
  WStar.UnitaryPreimage.inverse_dagger _ _ _ (repComparison_unitary E)

theorem repInverse_normal :
    (UnitaryRep.presentation 𝒵.Aut).Normal CBU.presentation (repEquivalence E).inverse :=
  WStar.Presentation.Normal.inverse (repEquivalence E) (liftToRep_normal E)

theorem repUnit_unitary (V : CBU.{h} bordisms partitionFunction identities.traceFolds) :
    (repEquivalence E).unitIso.inv.app V = TauCeti.dagger ((repEquivalence E).unitIso.hom.app V) :=
  WStar.UnitaryPreimage.unit_unitary _ _ _ (repComparison_unitary E) V

theorem repCounit_unitary (Y : UnitaryRep.{h} 𝒵.Aut) :
    (repEquivalence E).counitIso.inv.app Y = TauCeti.dagger ((repEquivalence E).counitIso.hom.app Y) :=
  repComparison_unitary E Y

end Wormholes.TracePairingData.Realization
