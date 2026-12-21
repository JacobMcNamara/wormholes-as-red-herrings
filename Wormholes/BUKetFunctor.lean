module

public import Wormholes.BUKetLift

/-!
# The ket of a simple sector as a fully faithful dagger functor

The coefficient action is specified by what it does to all vectors,
independently of the coordinates used to form the sum of copies.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup) (i : sectors.Index)
  {K L N : HilbertObject.{w}}

def ketMap (T : K.space →L[ℂ] L.space) : ketObj sectors i K ⟶ ketObj sectors i L :=
  ketLift sectors cylinders i ((ketEquiv sectors cylinders i L) ∘L T)

set_option maxHeartbeats 750000 in
theorem ketMap_apply (T : K.space →L[ℂ] L.space) (x : K.space) :
    sectorMap sectors cylinders i (ketMap sectors cylinders i T) (ketEquiv sectors cylinders i K x) =
      ketEquiv sectors cylinders i L (T x) :=
  by rw [ketMap, ketLift_apply]; rfl

theorem ketMap_id (K : HilbertObject.{w}) :
    ketMap sectors cylinders i (ContinuousLinearMap.id ℂ K.space) = 𝟙 (ketObj sectors i K) := by
  apply ket_ext sectors cylinders i
  intro x
  rw [ketMap_apply, sectorMap_id]
  rfl

theorem ketMap_comp (T : K.space →L[ℂ] L.space) (U : L.space →L[ℂ] N.space) :
    ketMap sectors cylinders i (U.comp T) = ketMap sectors cylinders i T ≫ ketMap sectors cylinders i U := by
  apply ket_ext sectors cylinders i
  intro x
  simp only [sectorMap_comp, ContinuousLinearMap.comp_apply, ketMap_apply]

theorem ketMap_dagger (T : K.space →L[ℂ] L.space) :
    ketMap sectors cylinders i T.adjoint = dagger (ketMap sectors cylinders i T) := by
  apply sectorMap_ext_of_support sectors cylinders i (fun _ hj => ket_other sectors cylinders L hj)
  rw [sectorMap_dagger]
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  obtain ⟨a,rfl⟩ := (ketEquiv sectors cylinders i L).surjective x
  obtain ⟨b,rfl⟩ := (ketEquiv sectors cylinders i K).surjective y
  rw [ketMap_apply, ketMap_apply, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map, ContinuousLinearMap.adjoint_inner_left]

theorem ketMap_surjective (f : ketObj sectors i K ⟶ ketObj sectors i L) :
    ∃ T : K.space →L[ℂ] L.space, ketMap sectors cylinders i T = f := by
  refine ⟨(ketEquiv sectors cylinders i L).symm ∘L sectorMap sectors cylinders i f ∘L ketEquiv sectors
    cylinders i K, ?_⟩
  apply ket_ext sectors cylinders i
  intro x
  rw [ketMap_apply]
  exact (ketEquiv sectors cylinders i L).apply_symm_apply _

theorem ketMap_injective :
    Function.Injective (ketMap sectors cylinders i (K := K) (L := L)) := by
  intro T U h
  apply ContinuousLinearMap.ext
  intro x
  apply (ketEquiv sectors cylinders i L).injective
  rw [← ketMap_apply, h, ketMap_apply]

def ketFunctor : HilbertObject.{w} ⥤ CBU.{w} bordisms partitionFunction traceFolds where
  obj := ketObj sectors i
  map f := ketMap sectors cylinders i f
  map_id := ketMap_id sectors cylinders i
  map_comp := ketMap_comp sectors cylinders i

instance ketFunctor_faithful : (ketFunctor.{w} sectors cylinders i).Faithful where
  map_injective {K L} _ _ h := ketMap_injective sectors cylinders i (K := K) (L := L) h

instance ketFunctor_full : (ketFunctor.{w} sectors cylinders i).Full where
  map_surjective := ketMap_surjective sectors cylinders i

theorem ketFunctor_dagger (f : K ⟶ L) :
    (ketFunctor sectors cylinders i).map (HilbertObject.dagger f) = dagger ((ketFunctor sectors cylinders
      i).map f) :=
  ketMap_dagger sectors cylinders i f

end Wormholes.TracePairingData.CBU
