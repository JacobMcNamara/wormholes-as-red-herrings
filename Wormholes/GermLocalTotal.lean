module

public import Wormholes.GermLocalSystem
public import Mathlib.Topology.Covering.Basic

/-!
# The covering space of a local system

The coordinate chosen at each point of the base need not vary continuously.
Neighborhoods instead follow the local section through each point of the
total space. Local composition of the frame changes makes these neighborhood
filters compatible, and it gives a simultaneous trivialization of all sheets
on a neighborhood of each base point.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.LocalSystem

open Filter Set TopologicalSpace
open scoped Topology

universe u w

variable {G : Type w} [Group G] {X : Type u} [TopologicalSpace X]

@[ext] structure Total (P : LocalSystem G X) where
  base : X
  coord : G

variable (P : LocalSystem G X)

/-- The local section through the point with coordinate `c` over `x`. -/
def sheet (x : X) (c : G) (y : X) : P.Total := ⟨y,P.chart x y * c⟩

@[simp] theorem sheet_self (x : X) (c : G) : P.sheet x c x = ⟨x,c⟩ := by
  simp [sheet,P.self]

@[simp] theorem sheet_base (x : X) (c : G) (y : X) : (P.sheet x c y).base = y := rfl

instance totalTopology : TopologicalSpace P.Total :=
  TopologicalSpace.mkOfNhds fun p => Filter.map (P.sheet p.base p.coord) (𝓝 p.base)

theorem nhds_total (x : X) (c : G) :
    𝓝 (⟨x,c⟩ : P.Total) = Filter.map (fun y => (⟨y,P.chart x y * c⟩ : P.Total)) (𝓝 x) := by
  refine nhds_mkOfNhds (fun p : P.Total => Filter.map (P.sheet p.base p.coord) (𝓝 p.base))
    _ ?_ ?_
  · rintro ⟨a,b⟩ s hs
    change ∀ᶠ y in 𝓝 a, P.sheet a b y ∈ s at hs
    change (⟨a,b⟩ : P.Total) ∈ s
    simpa only [sheet_self] using hs.self_of_nhds
  · rintro ⟨a,b⟩ s hs
    change ∀ᶠ y in 𝓝 a, P.sheet a b y ∈ s at hs
    change ∀ᶠ y in 𝓝 a, ∀ᶠ z in 𝓝 y, P.sheet y (P.chart a y * b) z ∈ s
    filter_upwards [P.local_comp a,hs.eventually_nhds] with y hy hs'
    filter_upwards [hy,hs'] with z hz h
    simpa only [sheet,← mul_assoc,hz] using h

theorem continuous_base : Continuous (Total.base : P.Total → X) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x,c⟩
  change Tendsto Total.base (𝓝 (⟨x,c⟩ : P.Total)) (𝓝 x)
  rw [P.nhds_total, tendsto_map'_iff]
  exact tendsto_id

theorem sheet_continuousAt_of_comp {x y : X} (c : G)
    (h : ∀ᶠ z in 𝓝 y, P.chart y z * P.chart x y = P.chart x z) :
    ContinuousAt (P.sheet x c) y := by
  change Tendsto (P.sheet x c) (𝓝 y) (𝓝 (⟨y,P.chart x y * c⟩ : P.Total))
  rw [P.nhds_total]
  refine tendsto_map.congr' ?_
  filter_upwards [h] with z hz
  simp only [sheet,← mul_assoc,hz]

theorem sheet_continuousAt (x : X) (c : G) : ContinuousAt (P.sheet x c) x :=
  P.sheet_continuousAt_of_comp c (P.local_comp x).self_of_nhds

theorem sheet_continuous_near (x : X) (c : G) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (P.sheet x c) y :=
  (P.local_comp x).mono fun _ h => P.sheet_continuousAt_of_comp c h

section Charts

variable [TopologicalSpace G] [DiscreteTopology G]

theorem evenly_covered (x : X) : IsEvenlyCovered (Total.base : P.Total → X) x G := by
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp (P.local_comp x)
  let V := (Total.base : P.Total → X) ⁻¹' U
  let f : V → U × G := fun p =>
    (⟨p.val.base,p.property⟩,(P.chart x p.val.base)⁻¹ * p.val.coord)
  let g : U × G → V := fun q => ⟨P.sheet x q.2 q.1.val,q.1.property⟩
  have cf : Continuous f := by
    apply Continuous.prodMk
    · exact (P.continuous_base.comp continuous_subtype_val).subtype_mk _
    · rw [continuous_iff_continuousAt]
      rintro ⟨⟨y,c⟩,hy⟩
      have he : ∀ᶠ q : P.Total in 𝓝 (⟨y,c⟩ : P.Total),
          (P.chart x q.base)⁻¹ * q.coord = (P.chart x y)⁻¹ * c := by
        rw [P.nhds_total,eventually_map]
        filter_upwards [hu hy] with z hz
        rw [← hz,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
      apply (continuousAt_const (y := (P.chart x y)⁻¹ * c)).congr
      filter_upwards [(continuous_subtype_val.tendsto (⟨⟨y,c⟩,hy⟩ : V)).eventually he] with q hq
      exact hq.symm
  have cg : Continuous g := by
    apply continuous_induced_rng.mpr
    rw [continuous_iff_continuousAt]
    intro q
    have h : ContinuousAt (P.sheet x q.2) q.1.val := P.sheet_continuousAt_of_comp _ (hu q.1.property)
    have hc : ContinuousAt (fun r : U × G => r.1.val) q :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    apply (h.comp_of_eq hc rfl).congr
    have he : ∀ᶠ r in 𝓝 q, r.2 = q.2 :=
      (continuous_snd.tendsto q).eventually
        (show ∀ᶠ c in 𝓝 q.2, c = q.2 by rw [nhds_discrete]; exact mem_pure.mpr rfl)
    filter_upwards [he] with r hr
    change P.sheet x q.2 r.1.val = P.sheet x r.2 r.1.val
    rw [hr]
  refine ⟨inferInstance,U,hx,ho,ho.preimage P.continuous_base,
    { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_,
      continuous_toFun := cf, continuous_invFun := cg },fun _ => rfl⟩
  · rintro ⟨⟨y,c⟩,hy⟩
    apply Subtype.ext
    change (⟨y,P.chart x y * ((P.chart x y)⁻¹ * c)⟩ : P.Total) = ⟨y,c⟩
    rw [mul_inv_cancel_left]
  · rintro ⟨⟨y,hy⟩,c⟩
    exact Prod.ext rfl (inv_mul_cancel_left (P.chart x y) c)

end Charts

theorem isCoveringMap_base : IsCoveringMap (Total.base : P.Total → X) := by
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  exact fun x => (P.evenly_covered x).to_isEvenlyCovered_preimage

end Wormholes.Spatial.Germ.LocalSystem
