module

public import Wormholes.GermFrameExtendMap
public import Wormholes.GermFrameRestrict

/-!
# Ambient representatives of maps of local systems

Pull the target frame rows back along the given ambient base map.
The fiber equation on the support then extends to an ambient map
germ, uniquely up to agreement near the compact support.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.FrameGerm

open Filter Set
open scoped Topology

universe u v w
variable {G : Type w} [Group G] {X : Type u} {Y : Type v}
  [TopologicalSpace X] [TopologicalSpace Y] {K : Set X} {L : Set Y}
  {c : X → X → G} {d : Y → Y → G}
  {P : LocalSystem G K} {Q : LocalSystem G L}

theorem Coherent.along {f : X → Y} {x : X} (h : Coherent d (f x))
    (hn : ∀ᶠ y in 𝓝 x, ContinuousAt f y) :
    Coherent (fun u v => d (f u) (f v)) x := by
  refine ⟨h.1, ?_⟩
  filter_upwards [hn, hn.self_of_nhds.tendsto.eventually h.2] with y hy he
  exact hy.tendsto.eventually he

theorem continuous_along (f : X → Y) (hf : MapsTo f K L)
    (hn : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContinuousAt f y) :
    Continuous (fun x : K => (⟨f x, hf x.property⟩ : L)) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (hn x x.property).self_of_nhds.comp continuous_subtype_val.continuousAt

theorem extend_along [T2Space X] [RegularSpace X] (hk : IsCompact K)
    (hc : Presents K c P) (hd : Presents L d Q) (f : X → Y) (hf : MapsTo f K L)
    (hn : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContinuousAt f y) {a : K → G}
    (ha : P.Intertwines Q (fun x => ⟨f x, hf x.property⟩) a) :
    ∃ b : X → G, (∀ x : K, b x.val = a x) ∧
      ∀ x ∈ K, Matches c (fun u v => d (f u) (f v)) b x := by
  classical
  let r := fun x : K => (⟨f x, hf x.property⟩ : L)
  let a₀ := fun x : X => if h : x ∈ K then a ⟨x, h⟩ else 1
  have h₀ (x : K) : a₀ x.val = a x := dite_eq_left x.property
  have he (x : K) : ∀ᶠ y : K in 𝓝 x, d (f x) (f y) * a₀ x = a₀ y * c x y := by
    filter_upwards [ha x, hc.2 x, ((continuous_along f hf hn).tendsto x).eventually
      (hd.2 (r x))] with y hy hcy hdy
    change d (f x) (f y) = Q.chart (r x) (r y) at hdy
    rw [hdy, h₀, h₀, hcy]
    exact hy
  have hm (x : X) (hx : x ∈ K) :
      ∀ᶠ y in 𝓝 x, y ∈ K → d (f x) (f y) * a₀ x = a₀ y * c x y := by
    exact eventually_nhdsWithin_iff.mp ((eventually_nhds_subtype_iff K ⟨x, hx⟩
      (fun y => d (f x) (f y) * a₀ x = a₀ y * c x y)).mp (he ⟨x, hx⟩))
  obtain ⟨b, hb, hmatch⟩ := extend_matches hk (Subset.refl K) hc.1
    (fun x hx => (hd.1 _ (hf hx)).along (hn x hx)) hm
  exact ⟨b, fun x => (hb x.property).trans (h₀ x), hmatch⟩

theorem intertwines_along (hc : Presents K c P) (hd : Presents L d Q)
    (f : X → Y) (hf : MapsTo f K L) (hn : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    {a : K → G} {b : X → G} (hb : ∀ x : K, b x.val = a x)
    (hm : ∀ x ∈ K, Matches c (fun u v => d (f u) (f v)) b x) :
    P.Intertwines Q (fun x => ⟨f x, hf x.property⟩) a := by
  let r := fun x : K => (⟨f x, hf x.property⟩ : L)
  intro x
  filter_upwards [(continuous_subtype_val.tendsto x).eventually (hm x x.property),
    hc.2 x, ((continuous_along f hf hn).tendsto x).eventually (hd.2 (r x))] with y hy hcy hdy
  change d (f x) (f y) = Q.chart (r x) (r y) at hdy
  change d (f x) (f y) * b x = b y * c x y at hy
  rw [hdy, hb, hb, hcy] at hy
  exact hy

omit [TopologicalSpace Y] in
theorem unique_along {f : X → Y} {a : K → G} {b b' : X → G}
    (hb : ∀ x : K, b x.val = a x) (hb' : ∀ x : K, b' x.val = a x)
    (hm : ∀ x ∈ K, Matches c (fun u v => d (f u) (f v)) b x)
    (hm' : ∀ x ∈ K, Matches c (fun u v => d (f u) (f v)) b' x) :
    b =ᶠ[𝓝ˢ K] b' := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  exact (hm x hx).unique (hm' x hx) ((hb ⟨x, hx⟩).trans (hb' ⟨x, hx⟩).symm)

theorem extend_along_iff [T2Space X] [RegularSpace X] (hk : IsCompact K)
    (hc : Presents K c P) (hd : Presents L d Q) (f : X → Y) (hf : MapsTo f K L)
    (hn : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContinuousAt f y) (a : K → G) :
    P.Intertwines Q (fun x => ⟨f x, hf x.property⟩) a ↔
      ∃ b : X → G, (∀ x : K, b x.val = a x) ∧
        ∀ x ∈ K, Matches c (fun u v => d (f u) (f v)) b x := by
  refine ⟨extend_along hk hc hd f hf hn, ?_⟩
  rintro ⟨b, hb, hm⟩
  exact intertwines_along hc hd f hf hn hb hm

end Wormholes.Spatial.Germ.FrameGerm
