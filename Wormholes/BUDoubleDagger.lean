module

public import Wormholes.VonNeumannDagger
public import Wormholes.VonNeumannCompleteness
public import TauCeti.CategoryTheory.Dagger.Functor

/-!
# Dagger and Banach homs of the double commutant

These instances use the existing adjoint and the uniform norm on
the regular multiplier families.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace Wormholes.TracePairingData.CBUvN

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

instance : DaggerCategory (CBUvN bordisms partitionFunction traceFolds) where
  dagger := vNDagger partitionFunction traceFolds
  dagger_id := vNDagger_id partitionFunction traceFolds
  dagger_comp := vNDagger_comp partitionFunction traceFolds
  dagger_dagger := vNDagger_invol partitionFunction traceFolds

instance : DaggerPreadditive (CBUvN bordisms partitionFunction traceFolds) where
  dagger_add := vNDagger_add partitionFunction traceFolds

instance : DaggerLinear ℂ (CBUvN bordisms partitionFunction traceFolds) where
  dagger_smul := vNDagger_smul partitionFunction traceFolds

scoped instance homGroup (X Y : CBUvN bordisms partitionFunction traceFolds) : NormedAddCommGroup (X ⟶ Y) :=
  vNNormedAddCommGroup partitionFunction traceFolds X.obj Y.obj

scoped instance homSpace (X Y : CBUvN bordisms partitionFunction traceFolds) : NormedSpace ℂ (X ⟶ Y) :=
  vNNormedSpace partitionFunction traceFolds X.obj Y.obj

scoped instance homComplete (X Y : CBUvN bordisms partitionFunction traceFolds) : CompleteSpace (X ⟶ Y) :=
  vNCompleteSpace partitionFunction traceFolds X.obj Y.obj

end Wormholes.TracePairingData.CBUvN
