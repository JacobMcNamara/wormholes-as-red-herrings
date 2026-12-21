module

public import Wormholes.SimpleTarget
public import Wormholes.GramScalar

/-!
# Families of equivariant comparisons with a simple target

At each index we compare a traced action and a stable family of arrows
to the same simple sector. The only scalar calculation required is in
ordinary matrices. The source identities follow from Schur's lemma and
the comparison of Gram values.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical

namespace Wormholes

universe u

/-- Include a distinguished target alongside the indices of the sources. -/
def withTarget {ι : Type*} (J : Type u) (I : ι → Type u) : Option ι → Type u
  | none => J
  | some i => I i

instance {ι : Type*} {J : Type u} {I : ι → Type u} [Fintype J] [∀ i, Fintype (I i)] :
    ∀ i, Fintype (withTarget J I i)
  | none => inferInstanceAs (Fintype J)
  | some i => inferInstanceAs (Fintype (I i))

namespace TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
  {ι : Type*} {J : Type u} {I : ι → Type u} {B K : ι → Type*}
  [Fintype J] [∀ i, Fintype (I i)] [∀ i, Group (B i)]
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : ProjectorImage bordisms partitionFunction
    traceFolds}
  {M : ∀ i, MatrixAction (B i) (I i)}
  (a : ∀ i, (X i).TracedAction (M i))
  (p : ∀ i, K i → MatrixMorphismPair (X i) Y (I i) J)
  (cylinders : bordisms.CylinderSemigroup) (T : ∀ i, sectors.Resolution (X i))
    (V : sectors.SectorDecomposition Y)

def simpleMaps (i) (k : K i) := (T i).decomposition.operator cylinders V (p i k).2

theorem simpleTarget [DecidableEq J] (hi : sectors.IntegralSectorDimensions cylinders)
    (y : Y.HSProjector) (hy : Y.IsMinimal) (hcard : Fintype.card J = Fintype.card (V.Ix cylinders))
    (hpos : 0 < Fintype.card J)
    (hgram : ∀ i, GramMatch (a i).hsProjector (Set.range (p i)))
    (hstable : ∀ i k g, ∃ l, (p i k).1 * (M i).mat g = (p i l).1 ∧
      (a i).act g ≫ (p i k).2 = (p i l).2)
    (hscalar : ∀ i k l, ∃ c : ℂ, (p i k).1 * (p i l).1ᴴ = c • (1 : Matrix J J ℂ)) :
    SimpleTarget (E := withTarget J I)
      (C := withTarget (V.Ix cylinders) (fun i => (T i).decomposition.Ix cylinders))
      (fun i => (M i).mat) (fun i => (a i).matrix cylinders (T i))
      (fun i k => (p i k).1) (simpleMaps p cylinders T V) where
  dimension := hcard
  action i := (a i).character cylinders (T i) hi
  stable i k g := by
    obtain ⟨l,hl,hr⟩ := hstable i k g
    refine ⟨l,hl,?_⟩
    exact ((T i).decomposition.operator_comp cylinders (T i).decomposition V _ _).symm.trans
      (congrArg ((T i).decomposition.operator cylinders V) hr)
  scalar i k l := by
    obtain ⟨c,hc⟩ := hscalar i k l
    refine ⟨c,?_,?_⟩
    · exact hc.trans (by unfold withTarget; dsimp; congr!)
    · exact ((hgram i).operator_scalar cylinders hi y hy (T i) V hcard hpos
        _ _ ⟨k,rfl⟩ ⟨l,rfl⟩ c hc).trans (by congr!)

end TracePairingData
end Wormholes
