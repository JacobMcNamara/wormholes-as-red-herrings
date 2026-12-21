module

public import Wormholes.BUYonedaTotal

/-!
# Representability with prescribed multiplicities

A normal linear dagger presheaf is represented by any object whose
multiplicity at each simple test agrees unitarily with the presheaf.
The comparison is characterized on elementary overlaps.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped Classical WStar.OppositeCategory

namespace Wormholes.TracePairingData.CBU

universe w u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X X' Y Y' V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

namespace Overlap

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000

variable (F : (CBU.{w} bordisms partitionFunction traceFolds)ᵒᵖ ⥤ HilbertCat.{0,max w v r} ℂ)
  [F.Additive] [F.Linear ℂ] [F.PreservesDagger]
  (n : presentation.opposite.Normal WStar.Hilbert.presentation F)
  (u : ∀ i, sectorHilbert sectors cylinders i Y ≃ₗᵢ[ℂ] F.obj (Opposite.op (sector sectors i)))

/-- The unitary prescribed on a total family of simple-sector vectors. -/
def representation (X : CBU.{w} bordisms partitionFunction traceFolds) :
    Overlap sectors cylinders X Y ≃ₗᵢ[ℂ] F.obj (Opposite.op X) :=
  orthogonalHilbertPairs (fun i => sectorHilbert sectors cylinders i Y) (fun i =>
    incomingSectorHilbert sectors cylinders i X)
    (vector sectors cylinders F u X) (vector_gram sectors cylinders F u X)
      (vector_orthogonal sectors cylinders F u X)
    (vector_dense sectors cylinders F n u X)

theorem representation_pure (i : sectors.Index) (y : sectorHilbert sectors cylinders i Y)
    (x : incomingSectorHilbert sectors cylinders i X) :
    representation sectors cylinders F n u X (pure sectors cylinders i y x) = vector sectors cylinders F u
      X i y x :=
  orthogonalHilbertPairs_pure (fun j => sectorHilbert sectors cylinders j Y) (fun j =>
    incomingSectorHilbert sectors cylinders j X)
    (vector sectors cylinders F u X) (vector_gram sectors cylinders F u X)
      (vector_orthogonal sectors cylinders F u X)
    (vector_dense sectors cylinders F n u X) i y x

theorem representation_natural (f : X ⟶ X') (z : Overlap sectors cylinders X' Y) :
    representation sectors cylinders F n u X (pre sectors cylinders Y f z) =
      WStar.Hilbert.pull F f (representation sectors cylinders F n u X' z) := by
  let a := (representation sectors cylinders F n u X).toContinuousLinearEquiv.toContinuousLinearMap
  let b := (representation sectors cylinders F n u X').toContinuousLinearEquiv.toContinuousLinearMap
  have e : a.comp (pre sectors cylinders Y f) = (WStar.Hilbert.pull F f).comp b := by
    apply ext sectors cylinders
    intro i y x
    change representation sectors cylinders F n u X (pre sectors cylinders Y f (pure sectors cylinders i y x)) =
      WStar.Hilbert.pull F f (representation sectors cylinders F n u X' (pure sectors cylinders i y x))
    rw [pre_pure, representation_pure, representation_pure, vector_natural]
  exact DFunLike.congr_fun e z

include n u in
theorem representable_of_blocks :
    ∃ e : against sectors cylinders Y ≅ F, e.inv = e.hom.dagger :=
  WStar.Hilbert.Pairing.exists_unitary F (pairing sectors cylinders) Y (representation sectors cylinders F n u)
    (representation_natural sectors cylinders F n u)

end Overlap
end Wormholes.TracePairingData.CBU
