module

public import Wormholes.BUKetFunctor
public import Wormholes.BUBlockTopology

/-!
# Linearity, isometry and bounded weak-star limits for the ket functor

The functor preserves complex linear combinations and the operator norm.
For a bounded net on its source Hilbert spaces, convergence of all matrix
coefficients is equivalent to weak-star convergence in the target category.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup) (i : sectors.Index)
  {K L : HilbertObject.{w}}

@[simp] theorem ketMap_norm (T : K.space →L[ℂ] L.space) : ‖ketMap sectors cylinders i T‖ = ‖T‖ := by
  rw [ketMap, ketLift_norm]
  have he (x : K.space) : ‖((ketEquiv sectors cylinders i L).toLinearIsometry.toContinuousLinearMap.comp T)
    x‖ = ‖T x‖ :=
    (ketEquiv sectors cylinders i L).norm_map (T x)
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
      (he x).trans_le (T.le_opNorm x)
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
      (he x).symm.trans_le (((ketEquiv sectors cylinders i L).toLinearIsometry.toContinuousLinearMap.comp
        T).le_opNorm x)

theorem ketMap_add (T U : K.space →L[ℂ] L.space) :
    ketMap sectors cylinders i (T + U) = ketMap sectors cylinders i T + ketMap sectors cylinders i U := by
  apply ket_ext sectors cylinders i
  intro x
  rw [ketMap_apply, sectorMap_add, add_apply, add_apply, ketMap_apply,
    ketMap_apply, map_add]

theorem ketMap_smul (c : ℂ) (T : K.space →L[ℂ] L.space) :
    ketMap sectors cylinders i (c • T) = c • ketMap sectors cylinders i T := by
  apply ket_ext sectors cylinders i
  intro x
  rw [ketMap_apply, sectorMap_smul, smul_apply, smul_apply, ketMap_apply, map_smul]

instance ketFunctor_additive : (ketFunctor.{w} sectors cylinders i).Additive where
  map_add := by
    intro K L f g
    exact ketMap_add sectors cylinders i (K := K) (L := L) f g

instance ketFunctor_linear : Functor.Linear ℂ (ketFunctor.{w} sectors cylinders i) where
  map_smul := by
    intro K L f c
    exact ketMap_smul sectors cylinders i (K := K) (L := L) c f

/-- The ket action on morphisms is a surjective linear isometry. -/
def ketMapEquiv (K L : HilbertObject.{w}) :
    (K.space →L[ℂ] L.space) ≃ₗᵢ[ℂ] (ketObj sectors i K ⟶ ketObj sectors i L) :=
  LinearIsometryEquiv.ofSurjective
    { toFun := ketMap sectors cylinders i
      map_add' := ketMap_add sectors cylinders i
      map_smul' := ketMap_smul sectors cylinders i
      norm_map' := ketMap_norm sectors cylinders i }
    (ketMap_surjective sectors cylinders i)

@[simp] theorem ketMapEquiv_apply (T : K.space →L[ℂ] L.space) :
    ketMapEquiv sectors cylinders i K L T = ketMap sectors cylinders i T := rfl

variable {α : Type*} {ℓ : Filter α} {T : α → K.space →L[ℂ] L.space} {U : K.space →L[ℂ] L.space}
  {M : ℝ}

/-- Each coefficient is weak-star continuous after applying the ket functor. -/
theorem tendsto_ketMap_coeff (h : Tendsto (fun a => weak (ketMap sectors cylinders i (T a))) ℓ
    (𝓝 (weak (ketMap sectors cylinders i U)))) (x : K.space) (y : L.space) :
    Tendsto (fun a => inner ℂ y (T a x)) ℓ (𝓝 (inner ℂ y (U x))) := by
  have hc := tendsto_blockCoeff sectors cylinders h i (ketEquiv sectors cylinders i K x)
    (ketEquiv sectors cylinders i L y)
  simpa only [ketMap_apply, LinearIsometryEquiv.inner_map_map] using hc

/-- On eventually bounded nets, weak operator convergence implies weak-star
convergence of the corresponding ket morphisms. -/
theorem tendsto_weak_ketMap (hb : ∀ᶠ a in ℓ, ‖T a‖ ≤ M)
    (h : ∀ (x : K.space) (y : L.space), Tendsto (fun a => inner ℂ y (T a x)) ℓ
      (𝓝 (inner ℂ y (U x)))) :
    Tendsto (fun a => weak (ketMap sectors cylinders i (T a))) ℓ (𝓝 (weak (ketMap sectors cylinders i U))) := by
  have hket : ∀ᶠ a in ℓ, ‖ketMap sectors cylinders i (T a)‖ ≤ M := by
    simpa only [ketMap_norm] using hb
  apply tendsto_weak_of_blockCoeff sectors cylinders hket
  intro j u v
  by_cases hj : j = i
  · subst j
    obtain ⟨x, rfl⟩ := (ketEquiv sectors cylinders i K).surjective u
    obtain ⟨y, rfl⟩ := (ketEquiv sectors cylinders i L).surjective v
    simp only [ketMap_apply, LinearIsometryEquiv.inner_map_map]
    exact h x y
  · let := ket_other sectors cylinders K hj
    rw [Subsingleton.elim u 0]
    simp only [map_zero]
    exact tendsto_const_nhds

theorem tendsto_weak_ketMap_iff (hb : ∀ a, ‖T a‖ ≤ M) :
    Tendsto (fun a => weak (ketMap sectors cylinders i (T a))) ℓ (𝓝 (weak (ketMap sectors cylinders i U))) ↔
      ∀ (x : K.space) (y : L.space), Tendsto (fun a => inner ℂ y (T a x)) ℓ
        (𝓝 (inner ℂ y (U x))) :=
  ⟨tendsto_ketMap_coeff sectors cylinders i, tendsto_weak_ketMap sectors cylinders i (Eventually.of_forall hb)⟩

end Wormholes.TracePairingData.CBU
