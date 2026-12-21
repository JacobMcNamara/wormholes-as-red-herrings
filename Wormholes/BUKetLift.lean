module

public import Wormholes.BUKetObject
public import Wormholes.BUSingleBlock

/-!
# The universal property of a sector with a Hilbert coefficient

An arrow out of a ket object with coefficient K is uniquely determined
by how it sends K into the corresponding multiplicity. Every bounded
linear map occurs with its original norm.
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

theorem ket_ext {f g : ketObj sectors i K ⟶ X}
    (h : ∀ x : K.space, sectorMap sectors cylinders i f (ketEquiv sectors cylinders i K x) =
                     sectorMap sectors cylinders i g (ketEquiv sectors cylinders i K x)) : f = g := by
  apply sectorMap_ext_of_support sectors cylinders i (fun _ hj => ket_other sectors cylinders K hj)
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (ketEquiv sectors cylinders i K).surjective y
  exact h x

def ketLift (T : K.space →L[ℂ] sectorHilbert sectors cylinders i X) : ketObj sectors i K ⟶ X :=
  singleBlock sectors cylinders i (T ∘L (ketEquiv sectors cylinders i K).symm)

theorem sectorMap_ketLift (T : K.space →L[ℂ] sectorHilbert sectors cylinders i X) :
    sectorMap sectors cylinders i (ketLift sectors cylinders i T) = T ∘L (ketEquiv sectors cylinders i K).symm :=
  sectorMap_singleBlock sectors cylinders i _

@[simp] theorem ketLift_apply (T : K.space →L[ℂ] sectorHilbert sectors cylinders i X) (x : K.space) :
    sectorMap sectors cylinders i (ketLift sectors cylinders i T) (ketEquiv sectors cylinders i K x) = T x := by
  rw [sectorMap_ketLift, ContinuousLinearMap.comp_apply]
  exact congrArg T ((ketEquiv sectors cylinders i K).symm_apply_apply x)

theorem ketLift_norm (T : K.space →L[ℂ] sectorHilbert sectors cylinders i X) :
    ‖ketLift sectors cylinders i T‖ = ‖T‖ := by
  apply le_antisymm
  · rw [ketLift, norm_singleBlock]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    exact (T.le_opNorm ((ketEquiv sectors cylinders i K).symm x)).trans_eq
      (congrArg (‖T‖ * ·) ((ketEquiv sectors cylinders i K).symm.norm_map x))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    rw [← ketLift_apply sectors cylinders i T x]
    exact ((sectorMap sectors cylinders i (ketLift sectors cylinders i T)).le_opNorm (ketEquiv sectors
      cylinders i K x)).trans
      (mul_le_mul (sectorMap_norm_le sectors cylinders i _) (le_of_eq ((ketEquiv sectors cylinders i
        K).norm_map x))
        (norm_nonneg _) (norm_nonneg _))

theorem ketLift_unique (f : ketObj sectors i K ⟶ X) :
    ketLift sectors cylinders i (K := K) (sectorMap sectors cylinders i f ∘L ketEquiv sectors cylinders i K) =
      f := by
  apply ket_ext sectors cylinders i
  intro x
  rw [ketLift_apply]
  rfl

def ketHomEquiv (K : HilbertObject.{w}) (X : CBU.{w} bordisms partitionFunction traceFolds) :
    (K.space →L[ℂ] sectorHilbert sectors cylinders i X) ≃ₗᵢ[ℂ] (ketObj sectors i K ⟶ X) where
  toFun := ketLift sectors cylinders i
  invFun f := sectorMap sectors cylinders i f ∘L ketEquiv sectors cylinders i K
  left_inv T := ContinuousLinearMap.ext (ketLift_apply sectors cylinders i T)
  right_inv := ketLift_unique sectors cylinders i
  map_add' T U := by
    apply ket_ext sectors cylinders i
    intro x
    rw [sectorMap_add, add_apply, ketLift_apply, ketLift_apply, ketLift_apply]
    rfl
  map_smul' c T := by
    apply ket_ext sectors cylinders i
    intro x
    rw [sectorMap_smul, smul_apply, ketLift_apply, ketLift_apply]
    rfl
  norm_map' := ketLift_norm sectors cylinders i

end Wormholes.TracePairingData.CBU
