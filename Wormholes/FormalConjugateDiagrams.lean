module

public import Wormholes.FormalConjugateExchange
public import Wormholes.FormalConjugateKet
public import Wormholes.FormalConjugateLeft
public import Wormholes.FormalConjugateRight
public import Wormholes.FormalConjugateReconstruction

/-!
# Gluing identities for formal boundaries
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms

universe u v r i a h h'

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

namespace ConjugationConvention.FormalBoundary

variable (conjugation₂ : ConjugationConvention boundaryGeometry) {partitionFunction₁ :
  PartitionFunction bordisms.reflection} (𝒵₂ : FunctorialQFT.{h} boundaryOps partitionFunction₁)
    {X Y D : FormalBoundary Obj}

variable (hc : Coherent boundaryGeometry)
include hc

theorem contractions : Contractions (ops conjugation₂) where
  exchange := exchange conjugation₂ hc
  left := contractLeft conjugation₂
  right := contractRight conjugation₂

theorem diagrams : Diagrams (geometry conjugation₂) :=
  (contractions conjugation₂ hc).diagramsOfConjugation (laws conjugation₂ hc)
    ((geometry conjugation₂).traceLaw_of_supertrace (closure conjugation₂) (cross conjugation₂))
    ((laws conjugation₂ hc).dualityOnCylinderPairs (ketLaws conjugation₂ hc))

theorem reconstructed_𝒯 {partitionFunction₂ : PartitionFunction (source boundaryGeometry).reflection}
    (𝒵₁ : FunctorialQFT.{h} (ops conjugation₂) partitionFunction₂) (X : FormalBoundary Obj) :
    (diagrams conjugation₂ hc).𝒯 𝒵₁ X = 𝒯 conjugation₂ 𝒵₁ X :=
  (agrees (partitionFunction := (partitionEquiv boundaryGeometry).symm partitionFunction₂) conjugation₂ 𝒵₁
    (diagrams conjugation₂ hc) X).symm

theorem reconstructed_square {partitionFunction₂ : PartitionFunction (source boundaryGeometry).reflection}
    (𝒵₁ : FunctorialQFT.{h} (ops conjugation₂) partitionFunction₂) (X : FormalBoundary Obj)
      (x : 𝒵₁.evolution.stateSpace X) :
    (diagrams conjugation₂ hc).𝒯 𝒵₁ X.bar ((diagrams conjugation₂ hc).𝒯 𝒵₁ X x) =
      ((bar_sq X).symm ▸ x : 𝒵₁.evolution.stateSpace X.bar.bar) := by
  erw [reconstructed_𝒯 conjugation₂ hc, reconstructed_𝒯 conjugation₂ hc]
  exact 𝒯_square conjugation₂ 𝒵₁ X x

/-- Spin statistics for every QFT on formal boundaries, including those originally
given on formal conjugates of the boundaries. -/
theorem spin_statistics {partitionFunction₂ : PartitionFunction (source boundaryGeometry).reflection}
    (𝒵₁ : FunctorialQFT.{h} (ops conjugation₂) partitionFunction₂) (X : FormalBoundary Obj)
      (x : 𝒵₁.evolution.stateSpace X) :
    𝒵₁.map ((ops conjugation₂).twist X) x = (𝒵₁.grade X).parity x :=
  𝒵₁.spin_statistics (diagrams conjugation₂ hc).laws.toGluingIdentities (geometry conjugation₂).twistLaws X x

end ConjugationConvention.FormalBoundary

end Wormholes.Bordisms
