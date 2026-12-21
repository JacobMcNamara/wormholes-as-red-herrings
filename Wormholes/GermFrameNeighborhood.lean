module

public import Wormholes.GermFrameExtend
public import Wormholes.GermFrameRestrict

/-!
# Bundles on compact supports come from open neighborhoods

The local frame relation holds on an open set, by coherence near
each point. Restriction to the original compact subset gives a
bundle isomorphism which is the identity in the given coordinates.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.FrameGerm

open Filter
open scoped Topology

open Set
universe u v w
variable {G : Type w} [Group G] {X : Type u} {Y : Type v}
  [TopologicalSpace X] [TopologicalSpace Y]
  {K A B : Set X} {c d : X → X → G} {a b : X → G} {x : X}

variable {P : LocalSystem G K}

theorem exists_presentation [T2Space X] [RegularSpace X] (hk : IsCompact K)
    (P : LocalSystem G K) : ∃ c, Presents K c P := by
  obtain ⟨p,e,h⟩ := chart_on_support P
  obtain ⟨c,hc⟩ := extend_system hk (fun x hx => (h x hx).2)
  refine ⟨c,fun x hx => (hc x hx).1,?_⟩
  intro x
  filter_upwards [(continuous_subtype_val.tendsto x).eventually (hc x x.property).2] with y hy
  exact (hy y.property).trans (e x y)

theorem coherent_open (c : X → X → G) : IsOpen {x | Coherent c x} :=
  isOpen_iff_mem_nhds.mpr fun _ h => Coherent.eventually h

theorem Presents.neighborhood (h : Presents K c P) :
    ∃ (U : Set X) (_ : IsOpen U) (s : K ⊆ U) (Q : LocalSystem G U),
      (∀ x y : U, Q.chart x y = c x.val y.val) ∧
      P.Intertwines Q (inclusion s) (fun _ => 1) := by
  let U := {x | Coherent c x}
  have s : K ⊆ U := fun _ hx => h.1 _ hx
  obtain ⟨Q,t⟩ := as_system (K := U) (c := c) (fun _ hx => hx)
  refine ⟨U,coherent_open c,s,Q,t,?_⟩
  intro x
  filter_upwards [h.2 x] with y hy
  rw [mul_one,one_mul,t]
  exact hy

theorem exists_neighborhood [T2Space X] [RegularSpace X] (hk : IsCompact K)
    (P : LocalSystem G K) :
    ∃ (U : Set X) (_ : IsOpen U) (s : K ⊆ U) (Q : LocalSystem G U),
      P.Intertwines Q (inclusion s) (fun _ => 1) := by
  obtain ⟨_,h⟩ := exists_presentation hk P
  obtain ⟨U,hu,s,Q,_,hQ⟩ := h.neighborhood
  exact ⟨U,hu,s,Q,hQ⟩

end Wormholes.Spatial.Germ.FrameGerm
