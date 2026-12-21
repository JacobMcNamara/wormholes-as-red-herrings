module

public import Wormholes.GermSectionGlue

/-!
# Shrinking two open neighborhoods in 𝓧-manifolds

The overlap can be confined to any prescribed neighborhood of the
compact intersection while each side stays inside its original domain.
-/

@[expose] public section

namespace Wormholes.Source

open TopologicalSpace Spatial.Germ

theorem shrink_pair {X : Type*} [TopologicalSpace X] [T2Space X] {K L : Set X}
    (hK : IsCompact K) (hL : IsCompact L) (U V W : Opens X)
    (ku : K ⊆ U) (lv : L ⊆ V) (hw : K ∩ L ⊆ W) :
    ∃ P Q : Opens X, K ⊆ P ∧ L ⊆ Q ∧ P ≤ U ∧ Q ≤ V ∧ P ⊓ Q ≤ W := by
  obtain ⟨P, Q, hp, hq, hpq⟩ :=
    SectionGerm.shrink_overlap (X := TopCat.of X) (W := W) hK hL hw
  exact ⟨P ⊓ U, Q ⊓ V, fun _ hx => ⟨hp hx, ku hx⟩, fun _ hx => ⟨hq hx, lv hx⟩,
    inf_le_right, inf_le_right, (inf_le_inf inf_le_left inf_le_left).trans hpq⟩

end Wormholes.Source
