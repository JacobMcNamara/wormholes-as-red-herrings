module

public import Wormholes.BUCompact

/-!
# Extending uniformly bounded finite rectangles

Normality of composition makes each prescribed entry a weak-star closed
condition. A cluster point of the finite rectangles satisfies all of these
conditions with the original norm bound, for arbitrary index sets.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds}

/-- Fixing one entry gives a weak-star closed condition on an arrow. -/
theorem isClosed_weak_entry {A B : CBU.{w} bordisms partitionFunction traceFolds} (u : A ⟶ X) (v : Y ⟶ B)
    (a : A ⟶ B) :
    IsClosed {φ : WeakDual ℂ (Predual X Y) | u ≫ fromWeak φ ≫ v = a} := by
  have hc := normal_precomp u (g := fun φ => fromWeak φ ≫ v)
    (continuous_weak_postcomp (X := X) v)
  have hw : IsClosed {φ : WeakDual ℂ (Predual X Y) |
      weak (u ≫ fromWeak φ ≫ v) = weak a} := isClosed_eq hc continuous_const
  have hi : Function.Injective (weak (X := A) (Y := B)) :=
    Function.LeftInverse.injective (g := fromWeak) fromWeak_weak
  simpa only [hi.eq_iff] using hw

/-- Uniformly bounded arrows realizing each finite rectangle of prescribed
entries yield one arrow realizing every entry with the same norm bound. -/
theorem exists_of_finite_rectangles {ι κ : Type*}
    {A : ι → CBU.{w} bordisms partitionFunction traceFolds} {B : κ → CBU.{w} bordisms partitionFunction
      traceFolds}
    (g : Finset ι × Finset κ → (X ⟶ Y))
    (u : ∀ i, A i ⟶ X) (v : ∀ j, Y ⟶ B j) (a : ∀ i j, A i ⟶ B j)
    {M : ℝ} (hg : ∀ r, ‖g r‖ ≤ M)
    (he : ∀ s t i j, i ∈ s → j ∈ t → u i ≫ g (s, t) ≫ v j = a i j) :
    ∃ f : X ⟶ Y, ‖f‖ ≤ M ∧ ∀ i j, u i ≫ f ≫ v j = a i j :=
  WStar.exists_of_finite_rectangles (homDual X Y).toLinearEquiv (homDual X Y).norm_map
    (fun i j f => u i ≫ f ≫ v j = a i j) (fun i j => isClosed_weak_entry (u i) (v j) (a i j))
    g hg he

end Wormholes.TracePairingData.CBU
