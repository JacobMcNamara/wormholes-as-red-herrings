module

public import Wormholes.BUExtendedSpace
public import Wormholes.BUOrthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The extended fiber of a simple sector

All multiplicities except the diagonal one vanish. In each diagonal copy,
the scalar one is the identity morphism, which already has norm one.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

namespace FiberSimple
variable {ι : Type*} (κ : ι → Type*) (E : ι → Type*)
  [∀ j, NormedAddCommGroup (E j)] (i : ι) [Fintype (κ i)]
  (off : ∀ j : ι, j ≠ i → Subsingleton (E j))

abbrev Rows := lp (fun d : Σ j, κ j => E d.1) 2

include off in
private theorem row_norm_sq (x : Rows κ E) :
    ‖x‖ ^ 2 = ∑ a : κ i, ‖x ⟨i,a⟩‖ ^ 2 := by
  have hs : Summable (fun a : Σ j, κ j => ‖x a‖ ^ 2) := by
    simpa using (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  have hn : ‖x‖ ^ 2 = ∑' a, ‖x a‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x
  rw [hn, hs.tsum_sigma, tsum_eq_single i]
  · exact tsum_fintype _
  · intro j hji
    have hz (a : κ j) : x ⟨j,a⟩ = 0 := (off j hji).elim _ _
    simp [hz]

variable [∀ j, NormedSpace ℂ (E j)] (e : ℂ ≃ₗᵢ[ℂ] E i)

def putRow (v : EuclideanSpace ℂ (κ i)) : Rows κ E :=
  ∑ a : κ i, lp.single (E := fun d : Σ j, κ j => E d.1) 2 ⟨i,a⟩ (e (v a))

private theorem putRow_apply (v : EuclideanSpace ℂ (κ i)) (a : κ i) :
    putRow κ E i e v ⟨i,a⟩ = e (v a) := by
  rw [putRow, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · exact lp.single_apply_self _ _ _
  · intro b _ hba
    apply lp.single_apply_ne
    intro heq
    exact hba (eq_of_heq (Sigma.mk.inj heq).2).symm

def readRow : Rows κ E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (κ i) where
  toFun x := WithLp.toLp 2 (fun a => e.symm (x ⟨i,a⟩))
  invFun v := putRow κ E i e v
  left_inv x := by
    apply lp.ext
    funext ⟨j,a⟩
    by_cases hj : j = i
    · subst j
      rw [putRow_apply]
      exact e.apply_symm_apply _
    · exact (off j hj).elim _ _
  right_inv v := by
    ext a : 1
    change e.symm (putRow κ E i e v ⟨i,a⟩) = v a
    rw [putRow_apply, LinearIsometryEquiv.symm_apply_apply]
  map_add' x y := by
    ext a : 1
    exact e.symm.map_add (x ⟨i,a⟩) (y ⟨i,a⟩)
  map_smul' c x := by
    ext a : 1
    exact e.symm.map_smul c (x ⟨i,a⟩)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, row_norm_sq κ E i off x]
    exact Finset.sum_congr rfl fun a _ => congrArg (fun r : ℝ => r^2) (e.symm.norm_map (x ⟨i,a⟩))

end FiberSimple

open FiberSimple

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup) (i : sectors.Index)

/-- The fiber over the chosen simple has precisely its prescribed coordinates. -/
def extendedSectorEquiv :
    EuclideanSpace ℂ (Fin (sectors.d cylinders i)) ≃ₗᵢ[ℂ] extendedSpace sectors cylinders (sector.{w} sectors
      i) :=
  (readRow (fun j => Fin (sectors.d cylinders j)) (fun j => sectorHilbert sectors cylinders j
    (sector.{w} sectors i)) i
    (fun _ h => blockOffDiagonal sectors cylinders h) (blockDiagonal sectors cylinders i)).symm

theorem extendedSectorEquiv_apply (v : EuclideanSpace ℂ (Fin (sectors.d cylinders i)))
    (a : Fin (sectors.d cylinders i)) :
    extendedSectorEquiv.{w} sectors cylinders i v ⟨i,a⟩ = blockDiagonal sectors cylinders i (v a) :=
  putRow_apply (fun j => Fin (sectors.d cylinders j)) (fun j => sectorHilbert sectors cylinders j
    (sector.{w} sectors i))
    i (blockDiagonal sectors cylinders i) v a

theorem extendedSectorEquiv_symm_apply (x : extendedSpace sectors cylinders (sector.{w} sectors i))
    (a : Fin (sectors.d cylinders i)) :
    (extendedSectorEquiv sectors cylinders i).symm x a = (blockDiagonal sectors cylinders i).symm (x ⟨i,a⟩) :=
      rfl

theorem extendedSectorEquiv_single (a : Fin (sectors.d cylinders i)) (z : ℂ) :
    extendedSectorEquiv.{w} sectors cylinders i (EuclideanSpace.single a z) =
      lp.single 2 (⟨i,a⟩ : sectors.SectorFiberIndex cylinders) (blockDiagonal sectors cylinders i z) := by
  apply (extendedSectorEquiv.{w} sectors cylinders i).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  ext b : 1
  rw [extendedSectorEquiv_symm_apply]
  by_cases hb : b = a
  · subst b
    rw [lp.single_apply_self, LinearIsometryEquiv.symm_apply_apply]
    simp [EuclideanSpace.single]
  · have h : (⟨i,b⟩ : sectors.SectorFiberIndex cylinders) ≠ ⟨i,a⟩ := fun h => hb (eq_of_heq (Sigma.mk.inj h).2)
    rw [lp.single_apply_ne _ _ _ h, map_zero]
    simp [EuclideanSpace.single, hb]

theorem extendedSectorEquiv_basisFun (a : Fin (sectors.d cylinders i)) :
    extendedSectorEquiv.{w} sectors cylinders i (EuclideanSpace.basisFun _ ℂ a) =
      lp.single 2 (⟨i,a⟩ : sectors.SectorFiberIndex cylinders) (𝟙 (sector sectors i)) := by
  rw [EuclideanSpace.basisFun_apply, extendedSectorEquiv_single]
  exact congrArg (fun x => lp.single (E := fun d : sectors.SectorFiberIndex cylinders =>
    sectorHilbert sectors cylinders d.1 (sector.{w} sectors i)) 2 (⟨i,a⟩ : sectors.SectorFiberIndex cylinders) x)
    (sectorScalars_one _ (sector_simple.{w} sectors cylinders i))

theorem extendedSectorEquiv_basisFun_self (a : Fin (sectors.d cylinders i)) :
    extendedSectorEquiv.{w} sectors cylinders i (EuclideanSpace.basisFun _ ℂ a) ⟨i,a⟩ =
      𝟙 (sector sectors i) := by
  rw [extendedSectorEquiv_basisFun]
  exact lp.single_apply_self (E := fun d : sectors.SectorFiberIndex cylinders =>
    sectorHilbert sectors cylinders d.1 (sector.{w} sectors i))
    2 ⟨i,a⟩ (𝟙 (sector sectors i))

end Wormholes.TracePairingData.CBU
