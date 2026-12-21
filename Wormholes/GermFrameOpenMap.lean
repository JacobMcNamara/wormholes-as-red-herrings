module

public import Wormholes.GermFrameNeighborhood
public import Wormholes.GermFrameAlong
public import Wormholes.GermLocalMap

/-!
# Maps of frame germs on open neighborhoods

The locus of simultaneous coherence, continuity and matching contains
a neighborhood of the source support. On it the original coordinate
formula gives a continuous equivariant map of the total spaces.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.FrameGerm

open Filter Set
open scoped Topology

universe u v w
variable {G : Type w} [Group G] {X : Type u} {Y : Type v}
  [TopologicalSpace X] [TopologicalSpace Y] {K : Set X} {L : Set Y}
  {c : X → X → G} {d : Y → Y → G} {b : X → G} {f : X → Y}

theorem open_map (hk : ∀ x ∈ K, Coherent c x) (hl : ∀ y ∈ L, Coherent d y)
    (hf : MapsTo f K L) (hn : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (hm : ∀ x ∈ K, Matches c (fun u v => d (f u) (f v)) b x) :
    ∃ (U : Set X) (V : Set Y) (_ : IsOpen U) (_ : IsOpen V)
      (_ : K ⊆ U) (_ : L ⊆ V) (h : MapsTo f U V) (P : LocalSystem G U) (Q : LocalSystem G V),
      (∀ x y : U, P.chart x y = c x.val y.val) ∧
      (∀ x y : V, Q.chart x y = d x.val y.val) ∧
      Continuous (fun x : U => (⟨f x, h x.property⟩ : V)) ∧
      P.Intertwines Q (fun x => ⟨f x, h x.property⟩) (fun x => b x.val) ∧
      Continuous (LocalSystem.mapTotal P Q (fun x => ⟨f x, h x.property⟩) (fun x => b x.val)) := by
  let V := {y | Coherent d y}
  let W := {x | Coherent c x ∧ f x ∈ V ∧ ContinuousAt f x ∧
    Matches c (fun u v => d (f u) (f v)) b x}
  let U := interior W
  have hu : IsOpen U := isOpen_interior
  have hv : IsOpen V := coherent_open d
  have hku : K ⊆ U := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    have hcx := hk x hx
    have hdx := hl _ (hf hx)
    have hx' := hn x hx
    have hmx := (hm x hx).eventually hcx (hdx.along hx')
    filter_upwards [hcx.eventually, hx'.self_of_nhds.tendsto.eventually hdx.eventually,
      hx', hmx] with y hy hy' hfy hmy
    exact ⟨hy,hy',hfy,hmy⟩
  have hw : U ⊆ W := interior_subset
  have h : MapsTo f U V := fun _ hx => (hw hx).2.1
  obtain ⟨P,hP⟩ := as_system (K := U) (c := c) (fun _ hx => (hw hx).1)
  obtain ⟨Q,hQ⟩ := as_system (K := V) (c := d) (fun _ hy => hy)
  have hn' (x : X) (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, ContinuousAt f y :=
    (hu.eventually_mem hx).mono fun _ hy => (hw hy).2.2.1
  have hc := continuous_along f h hn'
  have hi : P.Intertwines Q (fun x => ⟨f x, h x.property⟩) (fun x => b x.val) := by
    intro x
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (hw x.property).2.2.2] with y hy
    rw [hP,hQ]
    exact hy
  exact ⟨U,V,hu,hv,hku,fun _ hy => hl _ hy,h,P,Q,hP,hQ,hc,hi,
    (LocalSystem.continuous_mapTotal_iff P Q hc _).mpr hi⟩

end Wormholes.Spatial.Germ.FrameGerm
