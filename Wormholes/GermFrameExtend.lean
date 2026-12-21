module

public import Wormholes.GermFrameExtendMap

/-!
# Extending a discrete system from a compact support

In each local trivialization the transition data extend immediately.
Along the intersection of two compact pieces extend the identity
between their restrictions to a gauge on a neighborhood. Reframing
one piece by this gauge preserves every specified coordinate on the
support and permits gluing on the ambient space.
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

variable {p : X → X → G}

def ExtendsOn (K : Set X) (p c : X → X → G) (x : X) : Prop :=
  Coherent c x ∧ AgreesOn K (c x) (p x) x

theorem ExtendsOn.congr (h : ExtendsOn K p c x)
    (e : ∀ᶠ y in 𝓝 x, d y =ᶠ[𝓝 y] c y) : ExtendsOn K p d x := by
  refine ⟨h.1.congr (e.mono fun _ hy => hy.symm),?_⟩
  filter_upwards [e.self_of_nhds,h.2] with y hy he
  exact fun k => hy.trans (he k)

theorem ExtendsOn.reframe (h : ExtendsOn K p c x) (hx : x ∈ K)
    (e : ∀ z ∈ K, a z = 1) :
    ExtendsOn K p (fun y z => a z * c y z * (a y)⁻¹) x := by
  refine ⟨h.1.reframe a,?_⟩
  filter_upwards [h.2] with y hy
  intro ky
  rw [e x hx,e y ky,one_mul,inv_one,mul_one,hy ky]

theorem local_extension (x : X)
    (h : ∀ᶠ y in 𝓝 x, y ∈ K → ∀ᶠ z in 𝓝 y, z ∈ K → p y z * p x y = p x z) :
    ∃ V ∈ 𝓝 x, ∃ c, ∀ y ∈ K ∩ V, ExtendsOn K p c y := by
  let V := {y | y ∈ K → ∀ᶠ z in 𝓝 y, z ∈ K → p y z * p x y = p x z}
  refine ⟨V,h,fun y z => p x z * (p x y)⁻¹,?_⟩
  intro y hy
  constructor
  · have e := (Coherent.system (LocalSystem.trivial G X) y).reframe (p x)
    simpa only [LocalSystem.trivial,mul_one] using e
  · have w : ∀ᶠ z in 𝓝 y, z ∈ K → p y z * p x y = p x z := hy.2 hy.1
    filter_upwards [w] with z hz
    intro k
    rw [← hz k,mul_inv_cancel_right]

variable [T2Space X] [RegularSpace X]

theorem union_extension (s : A ⊆ K) (t : B ⊆ K) (ha : IsCompact A) (hb : IsCompact B)
    (hc : ∀ x ∈ A, ExtendsOn K p c x) (hd : ∀ x ∈ B, ExtendsOn K p d x) :
    ∃ r, ∀ x ∈ A ∪ B, ExtendsOn K p r x := by
  have eq (x) (hx : x ∈ A ∩ B) : ∀ᶠ y in 𝓝 x, y ∈ K → c x y * 1 = 1 * d x y := by
    filter_upwards [(hc x hx.1).2,(hd x hx.2).2] with y hy hz
    intro h
    rw [mul_one,one_mul,hy h,hz h]
  obtain ⟨b,hb₀,hm⟩ := extend_matches (a := fun _ => 1) (ha.inter hb)
    (inter_subset_left.trans s) (fun x hx => (hd x hx.2).1) (fun x hx => (hc x hx.1).1) eq
  let d' := fun y z => b z * d y z * (b y)⁻¹
  have e (x) (hx : x ∈ A ∩ B) : ∀ᶠ y in 𝓝 x, c y =ᶠ[𝓝 y] d' y := by
    filter_upwards [(hm x hx).eventually (hd x hx.2).1 (hc x hx.1).1] with y hy
    filter_upwards [hy] with z hz
    dsimp only [d']
    rw [← hz,mul_inv_cancel_right]
  obtain ⟨r,hr,hr'⟩ := paste_rows ha hb c d' e
  refine ⟨r,?_⟩
  rintro x (hx|hx)
  · exact (hc x hx).congr (hr x hx)
  · exact ((hd x hx).reframe (a := b) (t hx) (fun _ h => hb₀ h)).congr (hr' x hx)

theorem extend_system (hk : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ K → ∀ᶠ z in 𝓝 y, z ∈ K → p y z * p x y = p x z) :
    ∃ c, ∀ x ∈ K, ExtendsOn K p c x := by
  refine compact_local_of_eventually hk (fun A => ∃ c, ∀ x ∈ A, ExtendsOn K p c x)
    ⟨p,fun _ hx => (notMem_empty _ hx).elim⟩ ?_ ?_ (fun x hx => local_extension x (h x hx))
  · rintro A B s t ha hb ⟨c,hc⟩ ⟨d,hd⟩
    exact union_extension s t ha hb hc hd
  · rintro A B s ⟨c,hc⟩
    exact ⟨c,fun x hx => hc x (s hx)⟩

end Wormholes.Spatial.Germ.FrameGerm
