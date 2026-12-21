module

public import Wormholes.BUKetAdjunction

/-!
# Unit and counit of the ket adjunction

The unit identifies the Hilbert coefficient with its isotypic multiplicity.
The counit lifts the identity operator on the corresponding sector of X.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

attribute [local instance high] CategoryStruct.toQuiver

universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup) (i : sectors.Index)

-- Give composition the same universe expressions as the adjunction projections.
-- This keeps Lean from unfolding the underlying Hilbert-space construction.
/-- The coefficient isometry viewed as a Hilbert-space morphism. -/
def ketUnit (K : HilbertObject.{max v r t}) :
    (𝟭 HilbertObject.{max v r t}).obj K ⟶
      (CategoryTheory.Functor.comp.{max (max r t) v, max (max r t) v, max (max r t) v,
        max (max (r+1) (t+1)) (v+1), max (max (r+1) (t+1)) (v+1),
        max (max (r+1) (t+1)) (v+1)} (ketLeft.{t} sectors cylinders i)
          (ketRight.{t} sectors cylinders i)).obj K := by
  dsimp only [Functor.comp_obj, Functor.id_obj]
  unfold ketLeft ketRight ketFunctor sectorFunctor
  dsimp only
  unfold multiplicity
  exact (ketEquiv sectors cylinders i K : K.space →L[ℂ] sectorHilbert sectors cylinders i (ketObj sectors i K))

/-- The identity on the sector multiplicity lifted to a morphism of the completion. -/
def ketCounit (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :

      (CategoryTheory.Functor.comp.{max (max r t) v, max (max r t) v, max (max r t) v,
        max (max (r+1) (t+1)) (v+1), max (max (r+1) (t+1)) (v+1),
        max (max (r+1) (t+1)) (v+1)} (ketRight.{t} sectors cylinders i)
          (ketLeft.{t} sectors cylinders i)).obj X ⟶ (𝟭 (CBU.{max v r t} bordisms partitionFunction
          traceFolds)).obj X := by
  dsimp only [Functor.comp_obj, Functor.id_obj]
  unfold ketLeft ketRight ketFunctor sectorFunctor
  dsimp only
  exact ketLift sectors cylinders i (K := multiplicity (sector_simple sectors cylinders i) X) (X := X)
    (ContinuousLinearMap.id ℂ (sectorHilbert sectors cylinders i X))

theorem ketAdjunction_unit (K : HilbertObject.{max v r t}) :
    (ketAdjunction.{t} sectors cylinders i).unit.app K = ketUnit.{t} sectors cylinders i K := by
  rw [← Adjunction.homEquiv_id, ketAdjunction_homEquiv.{t}]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  unfold ketAdjEquiv ketUnit ketLeft ketRight ketFunctor sectorFunctor
  dsimp only
  have h : sectorMap sectors cylinders i (𝟙 (ketObj sectors i K)) ∘L
      (ketEquiv sectors cylinders i K : K.space →L[ℂ] sectorHilbert sectors cylinders i (ketObj sectors i K)) =
      (ketEquiv sectors cylinders i K : K.space →L[ℂ] sectorHilbert sectors cylinders i (ketObj sectors i
        K)) := by
    rw [sectorMap_id, ContinuousLinearMap.id_comp]
  exact h

theorem ketAdjunction_counit (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    (ketAdjunction.{t} sectors cylinders i).counit.app X = ketCounit.{t} sectors cylinders i X := by
  rw [← Adjunction.homEquiv_symm_id, ketAdjunction_homEquiv.{t}]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  unfold ketAdjEquiv ketCounit ketLeft ketRight ketFunctor sectorFunctor
  dsimp only
  rfl

end Wormholes.TracePairingData.CBU
