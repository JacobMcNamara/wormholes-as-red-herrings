module
public import Wormholes.MorphismLinkMatrix

/-! # Sums of supported-arrow object families -/
@[expose] public noncomputable section
open CategoryTheory Matrix
open scoped Classical
namespace Wormholes.TracePairingData.MorphismDiagrams

universe u
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {ι κ : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type u} {E' : κ → Type u} [∀ i, Fintype (E i)] [∀ j, Fintype (E' j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}

/-- The disjoint union of the two projection-object families. -/
@[reducible] def sumObj (X : ι → ProjectorImage bordisms partitionFunction traceFolds) (Y : κ → ProjectorImage bordisms partitionFunction traceFolds) :
    ι ⊕ κ → ProjectorImage bordisms partitionFunction traceFolds := Sum.elim X Y

def sumHSProjector (x : ∀ i, (X i).HSProjector) (y : ∀ j, (Y j).HSProjector) :
    ∀ p, (sumObj X Y p).HSProjector
  | .inl i => x i
  | .inr j => y j

def sumRes {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    (T : ∀ i, sectors.Resolution (X i)) (U : ∀ j, sectors.Resolution (Y j)) :
    ∀ p, sectors.Resolution (sumObj X Y p)
  | .inl i => T i
  | .inr j => U j

end Wormholes.TracePairingData.MorphismDiagrams
