module

public import Wormholes.BUNormal
public import Wormholes.BUFiniteRanges
public import Wormholes.OperatorWeakLimit

/-!
# Orthogonal direct sums and the weak-star topology

The finite sums of range projections converge weak-star to the
identity on the direct sum. Write the sum as the image of a projection
on Y and use the uniform operator norm bound and strong convergence
on each ⟨⟨A | Y⟩⟩.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds}

theorem tendsto_weak_of_strong {α : Type*} {l : Filter α}
    {g : α → (X ⟶ Y)} {f : X ⟶ Y} {M : ℝ}
    (hm : 0 ≤ M) (hb : ∀ᶠ t in l, ‖g t‖ ≤ M)
    (h : ∀ (A : Obj) (x : X.ambient.overlapSpace A),
      Tendsto (fun t => (g t).val.val A x) l (𝓝 (f.val.val A x))) :
    Tendsto (fun t => weak (g t)) l (𝓝 (weak f)) := by
  refine OperatorPredual.tendsto_evaluate_of_coefficients_eventually (operatorSpace X Y)
    (matrixEquiv X Y) (g := g) (g₀ := f) hm hb ?_
  intro i x y
  exact tendsto_const_nhds.inner (h i x)

def weakLinear (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (X ⟶ Y) →ₗ[ℂ] WeakDual ℂ (Predual X Y) where
  toFun := weak
  map_add' f g := congrArg StrongDual.toWeakDual ((homDual X Y).map_add f g)
  map_smul' c f := congrArg StrongDual.toWeakDual ((homDual X Y).map_smul c f)

variable {ι : Type w} (F : ι → CBU.{w} bordisms partitionFunction traceFolds)

theorem tendsto_weak_partial : Tendsto (fun s => weak (partialRange F s)) atTop
    (𝓝 (weak (𝟙 (sum F)))) :=
  tendsto_weak_of_strong zero_le_one (Eventually.of_forall (partial_norm_le F))
    (tendsto_partial F)

/-- The sum of the range projections is the actual corner identity in the
weak-star topology of its identified Banach predual. -/
theorem weak_sum_identity :
    HasSum (fun i => weak (dagger (ιSum F i) ≫ ιSum F i)) (weak (𝟙 (sum F))) := by
  have h (s : Finset ι) : weak (partialRange F s) =
      ∑ i ∈ s, weak (dagger (ιSum F i) ≫ ιSum F i) :=
    map_sum (weakLinear (sum F) (sum F)) (fun i => dagger (ιSum F i) ≫ ιSum F i) s
  have ht := tendsto_weak_partial F
  simp_rw [h] at ht
  exact ht

end Wormholes.TracePairingData.CBU
