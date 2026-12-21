module

public import Wormholes.BUWeakSum
public import Wormholes.OperatorOrthogonalSum

/-!
# Orthogonal joins in every endomorphism algebra

A family of pairwise orthogonal projections in a corner has a strong sum.
The coordinatewise sum is supported and intertwines the entire right
commutant. Finite partial sums also converge weak-star to the join.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {ι : Type*} {X : CBU.{w} bordisms partitionFunction traceFolds}

theorem strong_sum_mem (p : ι → (X ⟶ X))
    (q : ∀ A, X.ambient.overlapSpace A →L[ℂ] X.ambient.overlapSpace A)
    (hb : ∀ A, ‖q A‖ ≤ 1)
    (hsum : ∀ A x, HasSum (fun i => (p i).val.val A x) (q A x)) :
    ∃ u : X ⟶ X, ∀ A, u.val.val A = q A := by
  let T : X.ambient ⟶ X.ambient := BUSum.mkHom q hb (by
    intro A B U h x
    have ha := hsum A (X.ambient.right U h x)
    have hc : (fun i => (p i).val.val A (X.ambient.right U h x)) =
        (fun i => X.ambient.right U h ((p i).val.val B x)) :=
      funext fun i => (p i).val.property A B U h x
    rw [hc] at ha
    exact ha.unique ((X.ambient.right U h).hasSum (hsum B x)))
  have hf : X.projector ≫ T = T := by
    apply BUSum.arrow_ext
    intro A x
    have ha := hsum A (X.projector.val A x)
    have he : (fun i => (p i).val.val A (X.projector.val A x)) = (fun i => (p i).val.val A x) :=
      funext fun i => congrArg (fun f : X.ambient ⟶ X.ambient => f.val A x) (p i).property.1
    rw [he] at ha
    exact ha.unique (hsum A x)
  have hg : T ≫ X.projector = T := by
    apply BUSum.arrow_ext
    intro A x
    have ha : HasSum (fun i => X.projector.val A ((p i).val.val A x)) (X.projector.val A (q A x)) :=
      (X.projector.val A).hasSum (hsum A x)
    have he : (fun i => X.projector.val A ((p i).val.val A x)) = (fun i => (p i).val.val A x) :=
      funext fun i => congrArg (fun f : X.ambient ⟶ X.ambient => f.val A x) (p i).property.2
    rw [he] at ha
    exact ha.unique (hsum A x)
  exact ⟨⟨T,hf,hg⟩, fun _ => rfl⟩

theorem weak_sum_of_orthogonal (p : ι → (X ⟶ X))
    (hp : ∀ i, p i ≫ p i = p i) (hs : ∀ i, dagger (p i) = p i)
    (ho : ∀ i j, i ≠ j → p i ≫ p j = 0) (q : X ⟶ X)
    (hsum : ∀ A x, HasSum (fun i => (p i).val.val A x) (q.val.val A x)) :
    HasSum (fun i => weak (p i)) (weak q) := by
  let F : Finset ι → (X ⟶ X) := fun s => ∑ i ∈ s, p i
  have hb (s : Finset ι) : ‖F s‖ ≤ 1 := by
    obtain ⟨hi,ha⟩ := orthogonal_partial_projector p hp hs ho s
    exact projector_norm_le _ hi ha
  have h : Tendsto (fun s => weak (F s)) atTop (𝓝 (weak q)) := by
    apply tendsto_weak_of_strong zero_le_one (Eventually.of_forall hb)
    intro A x
    have he (s : Finset ι) : (F s).val.val A x = ∑ i ∈ s, (p i).val.val A x :=
      map_sum (applyVector X A x) p s
    simp_rw [he]
    exact hsum A x
  have he (s : Finset ι) : weak (F s) = ∑ i ∈ s, weak (p i) := map_sum (weakLinear X X) p s
  simp_rw [he] at h
  exact h

theorem orthogonal_sum (p : ι → (X ⟶ X))
    (hp : ∀ i, p i ≫ p i = p i) (hs : ∀ i, dagger (p i) = p i)
    (ho : ∀ i j, i ≠ j → p i ≫ p j = 0) :
    ∃ q : X ⟶ X, q ≫ q = q ∧ dagger q = q ∧ (∀ i, p i ≫ q = p i) ∧
      (∀ A x, HasSum (fun i => (p i).val.val A x) (q.val.val A x)) ∧
      HasSum (fun i => weak (p i)) (weak q) := by
  have he (A : Obj) := exists_orthogonal_sum (fun i => (p i).val.val A)
    (fun i => congrArg (fun f : X ⟶ X => f.val.val A) (hp i))
    (fun i => congrArg (fun f : X ⟶ X => f.val.val A) (hs i))
    (fun i j hij => congrArg (fun f : X ⟶ X => f.val.val A) (ho j i hij.symm))
  choose q hi ha hb hu hsum using he
  obtain ⟨u,heq⟩ := strong_sum_mem p q hb hsum
  have hu' (A : Obj) (x : X.ambient.overlapSpace A) :
      HasSum (fun i => (p i).val.val A x) (u.val.val A x) := by
    rw [heq]
    exact hsum A x
  refine ⟨u, ?_, ?_, ?_, hu', weak_sum_of_orthogonal p hp hs ho u hu'⟩
  · apply hom_ext
    apply BUSum.arrow_ext
    intro A x
    rw [comp_val, BUSum.comp_apply, heq]
    exact DFunLike.congr_fun (hi A) x
  · apply hom_ext
    apply BUSum.arrow_ext
    intro A x
    rw [dagger_val, BUSum.dagger_apply, heq, ha]
  · intro i
    apply hom_ext
    apply BUSum.arrow_ext
    intro A x
    rw [comp_val, BUSum.comp_apply, heq]
    exact DFunLike.congr_fun (hu A i) x

end Wormholes.TracePairingData.CBU
