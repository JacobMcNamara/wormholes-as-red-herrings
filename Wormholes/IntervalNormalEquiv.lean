module

public import Wormholes.IntervalNormalEquivEvolution

/-! # The same underlying unitary QFT in the two conjugation conventions

The Euclidean evolution operators, grading, tensorators and action of
unitary boundary isomorphisms are unchanged.
The conversion changes neither the partition function nor the spin action.
The antiunitary 𝒯̂ is reconstructed separately and is not used in this equivalence.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData

universe h h'

variable {partitionFunction : PartitionFunction sys.reflection}

/-- Read an appendix-convention theory as a normal-conjugation theory,
retaining every supplied field. -/
def toNormal (𝒵 : FunctorialQFT.{h} ops partitionFunction) : FunctorialQFT.{h} normalOps partitionFunction where
  evolution := toNormalEvolution 𝒵.evolution
  grade := 𝒵.grade
  tensor := 𝒵.tensor
  even_unit := 𝒵.even_unit
  even_op := 𝒵.even_op
  even_tensor := 𝒵.even_tensor
  tensor_naturality := 𝒵.tensor_naturality
  map := 𝒵.map
  post := 𝒵.post
  ident := 𝒵.ident
  comp := 𝒵.comp
  pair := 𝒵.pair
  unitL := 𝒵.unitL
  unitR := 𝒵.unitR
  assoc := 𝒵.assoc
  reassoc := 𝒵.reassoc
  swap := 𝒵.swap

/-- The inverse conversion, again retaining every supplied field. -/
def toAppendix (𝒵 : FunctorialQFT.{h} normalOps partitionFunction) :
    FunctorialQFT.{h} ops partitionFunction where
  evolution := toAppendixEvolution 𝒵.evolution
  grade := 𝒵.grade
  tensor := 𝒵.tensor
  even_unit := 𝒵.even_unit
  even_op := 𝒵.even_op
  even_tensor := 𝒵.even_tensor
  tensor_naturality := 𝒵.tensor_naturality
  map := 𝒵.map
  post := 𝒵.post
  ident := 𝒵.ident
  comp := 𝒵.comp
  pair := 𝒵.pair
  unitL := 𝒵.unitL
  unitR := 𝒵.unitR
  assoc := 𝒵.assoc
  reassoc := 𝒵.reassoc
  swap := 𝒵.swap

@[simp] theorem toAppendix_toNormal (𝒵 : FunctorialQFT.{h} ops partitionFunction) :
    toAppendix (toNormal 𝒵) = 𝒵 := rfl

@[simp] theorem toNormal_toAppendix (𝒵 : FunctorialQFT.{h} normalOps partitionFunction) :
    toNormal (toAppendix 𝒵) = 𝒵 := rfl

/-- Equivalence of the underlying QFT data, for every partition function. -/
def theoryEquiv (partitionFunction : PartitionFunction sys.reflection) :
    FunctorialQFT.{h} ops partitionFunction ≃ FunctorialQFT.{h} normalOps partitionFunction where
  toFun := toNormal
  invFun := toAppendix
  left_inv := toAppendix_toNormal
  right_inv := toNormal_toAppendix

@[simp] theorem toNormal_evolution (𝒵 : FunctorialQFT.{h} ops partitionFunction) :
    (toNormal 𝒵).evolution = toNormalEvolution 𝒵.evolution := rfl

@[simp] theorem toAppendix_evolution (𝒵 : FunctorialQFT.{h} normalOps partitionFunction) :
    (toAppendix 𝒵).evolution = toAppendixEvolution 𝒵.evolution := rfl

@[simp] theorem toNormal_grade (𝒵 : FunctorialQFT.{h} ops partitionFunction) (A : SignedPoints) :
    (toNormal 𝒵).grade A = 𝒵.grade A := rfl

@[simp] theorem toAppendix_grade (𝒵 : FunctorialQFT.{h} normalOps partitionFunction) (A : SignedPoints) :
    (toAppendix 𝒵).grade A = 𝒵.grade A := rfl

@[simp] theorem toNormal_tensor (𝒵 : FunctorialQFT.{h} ops partitionFunction) (A B : SignedPoints) :
    (toNormal 𝒵).tensor A B = 𝒵.tensor A B := rfl

@[simp] theorem toAppendix_tensor (𝒵 : FunctorialQFT.{h} normalOps partitionFunction) (A B : SignedPoints) :
    (toAppendix 𝒵).tensor A B = 𝒵.tensor A B := rfl

@[simp] theorem toNormal_map (𝒵 : FunctorialQFT.{h} ops partitionFunction)
    {A B : SignedPoints} (u : ops.Iso A B) : (toNormal 𝒵).map u = 𝒵.map u := rfl

@[simp] theorem toAppendix_map (𝒵 : FunctorialQFT.{h} normalOps partitionFunction)
    {A B : SignedPoints} (u : normalOps.Iso A B) : (toAppendix 𝒵).map u = 𝒵.map u := rfl

/-- The boundary spin operator is exactly the same unitary after conversion. -/
theorem toNormal_spin (𝒵 : FunctorialQFT.{h} ops partitionFunction) (A : SignedPoints)
    (x : 𝒵.evolution.stateSpace A) :
    (toNormal 𝒵).map (normalOps.twist A) x = 𝒵.map (ops.twist A) x := rfl

theorem toAppendix_spin (𝒵 : FunctorialQFT.{h} normalOps partitionFunction) (A : SignedPoints)
    (x : 𝒵.evolution.stateSpace A) :
    (toAppendix 𝒵).map (ops.twist A) x = 𝒵.map (normalOps.twist A) x := rfl

/-- Preserve the unitary family and all its monoidal compatibility laws. -/
def isoToNormal {𝒵 : FunctorialQFT.{h} ops partitionFunction} {𝒵' : FunctorialQFT.{h'} ops partitionFunction}
    (e : 𝒵.Iso 𝒵') : (toNormal 𝒵).Iso (toNormal 𝒵') :=
  ⟨e.val, e.property.preservesUnit, e.property.natural, e.property.boundary,
    e.property.even, e.property.tensor⟩

def isoToAppendix {𝒵 : FunctorialQFT.{h} normalOps partitionFunction}
    {𝒵' : FunctorialQFT.{h'} normalOps partitionFunction}
    (e : 𝒵.Iso 𝒵') : (toAppendix 𝒵).Iso (toAppendix 𝒵') :=
  ⟨e.val, e.property.preservesUnit, e.property.natural, e.property.boundary,
    e.property.even, e.property.tensor⟩

@[simp] theorem isoToNormal_val {𝒵 : FunctorialQFT.{h} ops partitionFunction} {𝒵' : FunctorialQFT.{h'} ops partitionFunction}
    (e : 𝒵.Iso 𝒵') : (isoToNormal e).val = e.val := rfl

@[simp] theorem isoToAppendix_val {𝒵 : FunctorialQFT.{h} normalOps partitionFunction}
    {𝒵' : FunctorialQFT.{h'} normalOps partitionFunction} (e : 𝒵.Iso 𝒵') :
    (isoToAppendix e).val = e.val := rfl

/-- All unitary monoidal isomorphisms correspond, with their components unchanged. -/
def isoEquiv (𝒵 : FunctorialQFT.{h} ops partitionFunction) (𝒵' : FunctorialQFT.{h'} ops partitionFunction) :
    𝒵.Iso 𝒵' ≃ (toNormal 𝒵).Iso (toNormal 𝒵') where
  toFun := isoToNormal
  invFun := isoToAppendix
  left_inv _ := rfl
  right_inv _ := rfl

end Wormholes.PinPair.IntervalModel.NormalConjugation
