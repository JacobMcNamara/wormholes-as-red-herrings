module

public import Wormholes.BUNormal
public import WStar.WeakCompact

/-!
# Weak-star compactness of closed norm balls of baby universe arrows

Banach–Alaoglu applies to the identified predual of the actual supported
hom space. A norm bound therefore yields a weak-star cluster arrow along
any nontrivial filter, without an assumption of separability.
-/

@[expose] public noncomputable section

open CategoryTheory Filter

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds}

/-- Closed norm balls in a hom space are compact for the weak-star topology. -/
theorem isCompact_weak_ball (X Y : CBU.{w} bordisms partitionFunction traceFolds) (M : ℝ) :
    IsCompact {φ : WeakDual ℂ (Predual X Y) | ‖fromWeak φ‖ ≤ M} :=
  WStar.isCompact_weak_ball (homDual X Y).toLinearEquiv (homDual X Y).norm_map M

/-- A cluster arrow of the same bound exists even if the bound only holds
frequently along the filter. -/
theorem exists_weak_mapClusterPt_of_frequently {α : Type*} (g : α → (X ⟶ Y)) (ℓ : Filter α)
    {M : ℝ} (hg : ∃ᶠ a in ℓ, ‖g a‖ ≤ M) :
    ∃ f : X ⟶ Y, ‖f‖ ≤ M ∧ MapClusterPt (weak f) ℓ (fun t => weak (g t)) :=
  WStar.exists_weak_mapClusterPt_of_frequently
    (homDual X Y).toLinearEquiv (homDual X Y).norm_map g ℓ hg

/-- Every uniformly bounded family has a weak-star cluster arrow along
each nontrivial filter. -/
theorem exists_weak_mapClusterPt {α : Type*} (g : α → (X ⟶ Y)) (ℓ : Filter α) [ℓ.NeBot]
    {M : ℝ} (hg : ∀ a, ‖g a‖ ≤ M) :
    ∃ f : X ⟶ Y, ‖f‖ ≤ M ∧ MapClusterPt (weak f) ℓ (fun t => weak (g t)) :=
  exists_weak_mapClusterPt_of_frequently g ℓ (Eventually.of_forall hg).frequently

end Wormholes.TracePairingData.CBU
