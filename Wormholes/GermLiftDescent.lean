module

public import Wormholes.GermLiftComposite

/-!
# The germ of a lift determines the germ on the base

Use local openness of the projection near the specified subset
of the source and surjectivity of the restriction to that subset.
Two maps of germs with the same lift then agree on the base.
-/

public section

namespace Wormholes.Spatial.Germ.Arrow

open Filter
open scoped Topology

variable {X Y A B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace A] [TopologicalSpace B]
  {S : Set X} {T : Set Y} {D : Set A} {E : Set B}
  {p : Projection D S} {q : Projection E T}
  {f : Arrow D E} {k l : Arrow S T}

theorem Lifts.base_unique_of_nhds_le (hf : f.Lifts p q k) (hg : f.Lifts p q l)
    (ho : ∀ y ∈ D, 𝓝 (p.proj y) ≤ (𝓝 y).map p.proj)
    (hs : ∀ x ∈ S, ∃ y ∈ D, p.proj y = x) : k = l := by
  obtain ⟨F, K, rfl, rfl, h⟩ := hf
  obtain ⟨L, rfl⟩ := l.exists_map
  apply mk_eq.mpr
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hs x hx
  refine EventuallyEq.filter_mono ?_ (ho y hy)
  exact eventuallyEq_map.mpr ((h y hy).symm.trans ((mk_lifts_iff F L).mp hg y hy))

theorem Lifts.base_unique (hf : f.Lifts p q k) (hg : f.Lifts p q l)
    (ho : IsOpenMap p.proj) (hs : ∀ x ∈ S, ∃ y ∈ D, p.proj y = x) : k = l :=
  hf.base_unique_of_nhds_le hg (fun y _ => ho.nhds_le y) hs

end Wormholes.Spatial.Germ.Arrow
