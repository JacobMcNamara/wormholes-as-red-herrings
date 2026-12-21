module

public import Wormholes.TensorCharacter
public import Wormholes.TransportDiagrams
public import Wormholes.SectorDecompositionUnitary

/-!
# A single diagram system for all presentations of a projected product

An arbitrary family of objects is identified unitarily with a fixed
object carrying a traced action. The comparison at different labels
uses rectangular matrices. A source permutation transported along the
given identifications transfers to the matching matrix on basis words.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData.ProjectorImage.TracedAction

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
  {I J E : Type*} [Group J] [Fintype E] {M : MatrixAction J E}
  {X : ProjectorImage bordisms partitionFunction traceFolds} (a : X.TracedAction M) (cylinders :
    bordisms.CylinderSemigroup)
  (resolution : sectors.Resolution X) (hi : sectors.IntegralSectorDimensions cylinders)
  {Y : I → ProjectorImage bordisms partitionFunction traceFolds} (V : ∀ i, sectors.SectorDecomposition (Y i))
  (e : ∀ i, X ≅ Y i) (he : ∀ i, (e i).inv = imageDagger partitionFunction traceFolds (e i).hom)
  {E' : I → Type*} [∀ i, Fintype (E' i)] (U : ∀ i, Matrix (E' i) E ℂ)
  (hu : ∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1)

def identification (i : I) := resolution.decomposition.operator cylinders (V i) (e i).hom

include he in
theorem unitary_identification (i : I) :
    letI : DecidableEq (resolution.decomposition.Ix cylinders) := fun _ _ => Classical.propDecidable _
    letI : DecidableEq ((V i).Ix cylinders) := fun _ _ => Classical.propDecidable _
    (identification cylinders resolution V e i)ᴴ * identification cylinders resolution V e i = 1 ∧
      identification cylinders resolution V e i * (identification cylinders resolution V e i)ᴴ = 1 :=
  by
    have h := resolution.decomposition.operator_unitary cylinders (V i) (e i) (he i)
    exact ⟨h.1.trans (by congr!), h.2.trans (by congr!)⟩

def wordDiagrams : MatrixDiagrams E' (fun i => (V i).Ix cylinders) :=
  (a.character cylinders resolution hi).transport U (identification cylinders resolution V e)
    hu (unitary_identification cylinders resolution V e he)

theorem word_member (i j : I) (g : J) :
    (U i * M.mat g * (U j)ᴴ,
      (V j).operator cylinders (V i) ((e j).inv ≫ a.act g ≫ (e i).hom)) ∈
      (a.wordDiagrams cylinders resolution hi V e he U hu).hom i j := by
  rw [← resolution.decomposition.operator_transport cylinders (V j) (V i) (e j) (e i) (he j)]
  exact (a.character cylinders resolution hi).transport_member U (identification cylinders resolution V e)
    hu (unitary_identification cylinders resolution V e he) i j g

theorem transfer_word (i j : I) (g : J) :
    (a.wordDiagrams cylinders resolution hi V e he U hu).transfer i j
      ((V j).operator cylinders (V i) ((e j).inv ≫ a.act g ≫ (e i).hom)) =
        U i * M.mat g * (U j)ᴴ :=
  (a.wordDiagrams cylinders resolution hi V e he U hu).transfer_pair i j
    (U i * M.mat g * (U j)ᴴ, (V j).operator cylinders (V i) ((e j).inv ≫ a.act g ≫ (e i).hom))
    (a.word_member cylinders resolution hi V e he U hu i j g)

end Wormholes.TracePairingData.ProjectorImage.TracedAction
