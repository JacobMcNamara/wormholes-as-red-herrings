module

public import Wormholes.BUKetObject
public import Wormholes.BULiftSum

/-!
# Realizing arbitrary families of multiplicities

A family of coefficient Hilbert spaces determines a completed object
by summing its sector kets. In each multiplicity space, projection onto
the matching ket is inverse to the corresponding summand inclusion.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup)
  (K : sectors.Index → HilbertObject.{max v r t})

set_option maxHeartbeats 400000

section

variable {I : Type (max v r)} (A : I → CBU.{max t v r} bordisms partitionFunction traceFolds)
  {U V : CBU.{max v r t} bordisms partitionFunction traceFolds}

theorem liftedSum_isometry (i : I) :
    liftedSumIn.{t} A i ≫ dagger (liftedSumIn.{t} A i) = 𝟙 _ :=
  ιSum_dagger (fun k : ULift.{t} I => A k.down) (ULift.up i)

/-- An arrow into a sum factors through the only summand with nonzero hom space. -/
theorem liftedSum_supported (i : I) (z : ∀ j, j ≠ i → Subsingleton (U ⟶ A j))
    (x : U ⟶ liftedSum.{t} A) :
    x ≫ dagger (liftedSumIn.{t} A i) ≫ liftedSumIn.{t} A i = x := by
  have h : ∀ j, (x ≫ dagger (liftedSumIn.{t} A i) ≫ liftedSumIn.{t} A i) ≫
      dagger (liftedSumIn.{t} A j) = x ≫ dagger (liftedSumIn.{t} A j) := by
    intro j
    by_cases e : j = i
    · subst j
      rw [Category.assoc, Category.assoc, liftedSum_isometry.{t}, Category.comp_id]
    · exact (z j e).elim _ _
  apply (daggerEquiv _ _).injective
  refine liftedSum_ext.{t} A (fun j => ?_)
  have eq := congrArg dagger (h j)
  rw [dagger_comp, dagger_dagger, dagger_comp x (dagger (liftedSumIn.{t} A j)),
    dagger_dagger] at eq
  exact eq

/-- An isometry whose image contains a full multiplicity gives a unitary there. -/
def supportedBlock (i : sectors.Index) (f : U ⟶ V) (hf : f ≫ dagger f = 𝟙 _)
    (hs : ∀ x : sector sectors i ⟶ V, x ≫ dagger f ≫ f = x) :
    sectorHilbert sectors cylinders i U ≃ₗᵢ[ℂ] sectorHilbert sectors cylinders i V where
  toFun := sectorMap sectors cylinders i f
  invFun := sectorMap sectors cylinders i (dagger f)
  left_inv x := by
    have h := sectorMap_comp sectors cylinders i f (dagger f)
    rw [hf, sectorMap_id] at h
    exact DFunLike.congr_fun h.symm x
  right_inv x := (Category.assoc (show sector sectors i ⟶ V from x) (dagger f) f).trans (hs x)
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' x := by
    have h := sectorMap_comp sectors cylinders i f (dagger f)
    rw [hf, sectorMap_id, sectorMap_dagger] at h
    have e := DFunLike.congr_fun h.symm x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e
    change ‖sectorMap sectors cylinders i f x‖ = ‖x‖
    rw [← Real.sqrt_sq (norm_nonneg (sectorMap sectors cylinders i f x)), ← Real.sqrt_sq (norm_nonneg x),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_left, e]

/-- Extract the matching block if all other summands are orthogonal to the simple. -/
def liftedSumBlock (i : sectors.Index) (k : I)
    (z : ∀ j, j ≠ k → Subsingleton (sectorHilbert sectors cylinders i (A j))) :
    sectorHilbert sectors cylinders i (A k) ≃ₗᵢ[ℂ] sectorHilbert sectors cylinders i (liftedSum.{t} A) :=
  supportedBlock.{t} sectors cylinders i (liftedSumIn.{t} A k) (liftedSum_isometry.{t} A k)
    (liftedSum_supported.{t} A (U := sector sectors i) k z)

end

/-- Assemble the multiplicities in a sum universe containing the sector index. -/
abbrev sectorSum : CBU.{max v r t} bordisms partitionFunction traceFolds :=
  liftedSum.{t} (fun i => ketObj sectors i (K i))

namespace sectorSum

/-- The object has exactly the prescribed Hilbert space in each sector. -/
def multiplicity (i : sectors.Index) : (K i).space ≃ₗᵢ[ℂ] sectorHilbert sectors cylinders i (sectorSum.{t}
    sectors K) :=
  (ketEquiv sectors cylinders i (K i)).trans
    (liftedSumBlock.{t} sectors cylinders (fun j => ketObj sectors j (K j)) i i
      (fun j h => ket_other sectors cylinders (K j) h.symm))

end sectorSum
end Wormholes.TracePairingData.CBU
