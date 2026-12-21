module

public import Wormholes.GermFrameExtendMap

/-!
# Restricting ambient frames to a support

A chart on the support can be written using ambient arguments by assigning
arbitrary values outside the support. Its composition law then holds with
both nearby points constrained to the support. Conversely an ambient
coherence law restricts directly to a local system on the support.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ.FrameGerm

open Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] {K : Set X}

/-- Coherent ambient frames whose row germs on the support are the given ones. -/
def Presents (K : Set X) (c : X → X → G) (P : LocalSystem G K) : Prop :=
  (∀ x ∈ K, Coherent c x) ∧ ∀ x : K, ∀ᶠ y in 𝓝 x, c x.val y.val = P.chart x y

theorem chart_on_support (P : LocalSystem G K) :
    ∃ p : X → X → G, (∀ x y : K, p x.val y.val = P.chart x y) ∧
      ∀ x ∈ K, p x x = 1 ∧ ∀ᶠ y in 𝓝 x, y ∈ K →
        ∀ᶠ z in 𝓝 y, z ∈ K → p y z * p x y = p x z := by
  classical
  let p : X → X → G := fun x y =>
    if hx : x ∈ K then if hy : y ∈ K then P.chart ⟨x,hx⟩ ⟨y,hy⟩ else 1 else 1
  have he (x y : K) : p x.val y.val = P.chart x y := by
    simp only [p,dite_eq_left x.property,dite_eq_left y.property]
  refine ⟨p,he,?_⟩
  intro x hx
  refine ⟨(he ⟨x,hx⟩ ⟨x,hx⟩).trans (P.self _),?_⟩
  have hc := P.local_comp ⟨x,hx⟩
  rw [nhds_subtype_eq_comap,eventually_comap] at hc
  filter_upwards [hc] with y hy
  intro ky
  have hz := hy ⟨y,ky⟩ rfl
  rw [nhds_subtype_eq_comap,eventually_comap] at hz
  filter_upwards [hz] with z hz'
  intro kz
  rw [he ⟨y,ky⟩ ⟨z,kz⟩,he ⟨x,hx⟩ ⟨y,ky⟩,he ⟨x,hx⟩ ⟨z,kz⟩]
  exact hz' ⟨z,kz⟩ rfl

theorem as_system {c : X → X → G} (h : ∀ x ∈ K, Coherent c x) :
    ∃ P : LocalSystem G K, ∀ x y : K, P.chart x y = c x.val y.val := by
  refine ⟨{ chart := fun x y => c x.val y.val
            self := fun x => (h _ x.property).1
            local_comp := ?_ },fun _ _ => rfl⟩
  intro x
  filter_upwards [(continuous_subtype_val.tendsto x).eventually (h _ x.property).2] with y hy
  exact (continuous_subtype_val.tendsto y).eventually hy

end Wormholes.Spatial.Germ.FrameGerm
