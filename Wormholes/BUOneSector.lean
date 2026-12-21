module

public import Wormholes.BUCounitComparison
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# The canonical equivalence in the one-sector case

When the chosen sector is the only one, its central projection is the
identity on every object. The counit of the ket adjunction is then unitary.
Conversely, a different sector has zero multiplicity in every ket object,
preventing essential surjectivity.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup) (i : sectors.Index)

theorem centralBlock_eq_id_of_subsingleton (h : Subsingleton sectors.Index)
    (X : CBU.{t} bordisms partitionFunction traceFolds) : centralBlock sectors cylinders i X = 𝟙 X := by
  apply sectorMap_ext sectors cylinders
  intro j
  rw [h.elim j i, sectorMap_centralBlock, sectorMap_id]

/-- Each object is unitarily recovered from its one multiplicity space. -/
def oneSectorEvaluation (h : Subsingleton sectors.Index) (X : CBU.{max v r t} bordisms partitionFunction
    traceFolds) :
    part.{t} sectors cylinders i X ≅ X where
  hom := evaluation.{t} sectors cylinders i X
  inv := dagger (evaluation.{t} sectors cylinders i X)
  hom_inv_id := evaluation_isometry.{t} sectors cylinders i X
  inv_hom_id := (evaluation_range.{t} sectors cylinders i X).trans (centralBlock_eq_id_of_subsingleton sectors
    cylinders i h X)

theorem oneSectorEvaluation_unitary (h : Subsingleton sectors.Index)
    (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    (oneSectorEvaluation.{t} sectors cylinders i h X).inv = dagger (oneSectorEvaluation.{t} sectors cylinders
      i h X).hom :=
  rfl

include cylinders in
/-- An isomorphism onto another simple sector would have zero inverse. -/
theorem sector_eq_of_iso_ket {K : HilbertObject.{t}} {j : sectors.Index}
    (e : ketObj sectors i K ≅ sector sectors j) : j = i := by
  by_contra h
  have hz : e.inv = 0 := (ket_other sectors cylinders K h).elim _ _
  apply (sector_simple.{t} sectors cylinders j).1
  rw [← e.inv_hom_id, hz, Limits.zero_comp]

theorem ketFunctor_essSurj_iff :
    (ketFunctor.{max v r t} sectors cylinders i).EssSurj ↔ Subsingleton sectors.Index := by
  constructor
  · intro hs
    have hi (j : sectors.Index) : j = i := by
      obtain ⟨K, ⟨e⟩⟩ := hs.mem_essImage (sector sectors j)
      exact sector_eq_of_iso_ket sectors cylinders i (K := K) (j := j) e
    exact ⟨fun j k => (hi j).trans (hi k).symm⟩
  · intro h
    exact ⟨fun X => ⟨coeff.{t} sectors cylinders i X, ⟨oneSectorEvaluation.{t} sectors cylinders i h X⟩⟩⟩

/-- Precisely in the one-sector case the canonical ket functor is an
equivalence of categories. -/
theorem ketFunctor_isEquivalence_iff :
    (ketFunctor.{max v r t} sectors cylinders i).IsEquivalence ↔ Subsingleton sectors.Index :=
  ⟨fun h => (ketFunctor_essSurj_iff.{t} sectors cylinders i).mp h.essSurj,
    fun h => { essSurj := (ketFunctor_essSurj_iff.{t} sectors cylinders i).mpr h }⟩

/-- The equivalence with the sector multiplicity functor as inverse. -/
def oneSectorEquivalence (h : Subsingleton sectors.Index) :
    HilbertObject.{max v r t} ≌ CBU.{max v r t} bordisms partitionFunction traceFolds := by
  letI : (ketLeft.{t} sectors cylinders i).IsEquivalence :=
    (ketFunctor_isEquivalence_iff.{t} sectors cylinders i).mpr h
  exact (ketAdjunction.{t} sectors cylinders i).toEquivalence

set_option maxHeartbeats 850000 in
theorem oneSectorEquivalence_counit (h : Subsingleton sectors.Index)
    (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    (oneSectorEquivalence.{t} sectors cylinders i h).counitIso.hom.app X = evaluation.{t} sectors cylinders
      i X :=
  ketAdjunction_evaluation.{t} sectors cylinders i X

end Wormholes.TracePairingData.CBU
