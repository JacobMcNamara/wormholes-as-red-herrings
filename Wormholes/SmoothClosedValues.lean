module

public import Wormholes.SmoothReflection
public import Wormholes.SmoothSpaceBarDual

/-!
# Closed value on spaces with finitely many components
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable

variable {E H N : Type*} [TopologicalSpace E] [TopologicalSpace H] [TopologicalSpace N]
  {π : E → M} {ρ : H → N}

section
variable [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]

theorem closedValue_map (f : M ≃ₜ N) (g : E ≃ₜ H)
    (he : ∀ z, ρ (g z) = f (π z)) : closedValue ρ = closedValue π :=
  value_map f g (Set.image_empty _) he

theorem closedValue_sum :
    let := finite_components_sum (M := M) (N := N)
    closedValue (Sum.map π ρ) = closedValue π * closedValue ρ := by
  let := finite_components_sum (M := M) (N := N)
  have h : (∅ : Set M).disjSum (∅ : Set N) = ∅ := by simp [Set.disjSum]
  exact (value_map (π := Sum.map π ρ) (ρ := Sum.map π ρ)
    (B := (∅ : Set M).disjSum (∅ : Set N)) (C := ∅)
    (Homeomorph.refl _) (Homeomorph.refl _) (by rw [h]; simp) (fun _ => rfl)).trans value_sum

theorem closedValue_sign : closedValue π = 1 ∨ closedValue π = -1 := value_cases _ _

theorem closedValue_real : star (closedValue π) = closedValue π := value_real _ _

end

theorem closedValue_empty [IsEmpty M] : closedValue π = 1 := by
  let : IsEmpty (ClosedPart (∅ : Set M)) := ⟨fun c => by
    obtain ⟨x,_⟩ := part_nonempty c.val
    exact isEmptyElim x⟩
  exact value_empty _ _

theorem closedValue_connected [ConnectedSpace M] :
    closedValue π = if HasSection π Set.univ then -1 else 1 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let c : ClosedPart (∅ : Set M) := ⟨ConnectedComponents.mk x,by simp⟩
  let : Unique (ClosedPart (∅ : Set M)) := ⟨⟨c⟩,fun _ => Subsingleton.elim _ _⟩
  have he : c.points = Set.univ := by
    ext y
    exact iff_of_true (show ConnectedComponents.mk y = c.val from Subsingleton.elim _ _) (mem_univ _)
  exact (value_of_unique _ π c).trans (by rw [he])

theorem Space.bar_reality {α : Type*} (X : Space α) :
    X.bar.amplitude = star X.amplitude := by
  rw [X.bar_amplitude]
  exact (value_real _ _).symm

end Wormholes.SmoothOne
