module

public import Wormholes.GermLocalTotal

/-!
# Equivariant maps between the total spaces of local systems

The value at the chosen point of each fiber determines the value on the
whole fiber by right equivariance. In the local sheets the continuity
condition becomes the intertwining identity, with no continuity condition
on the chosen points of the fibers.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ.LocalSystem

open Filter
open scoped Topology

universe u v w
variable {G : Type w} [Group G] {X : Type u} {Y : Type v}
  [TopologicalSpace X] [TopologicalSpace Y] (P : LocalSystem G X) (Q : LocalSystem G Y)

def mapTotal (f : X → Y) (a : X → G) (p : P.Total) : Q.Total :=
  ⟨f p.base, a p.base * p.coord⟩

@[simp] theorem mapTotal_base (f : X → Y) (a : X → G) (p : P.Total) :
    (mapTotal P Q f a p).base = f p.base := rfl

@[simp] theorem mapTotal_coord (f : X → Y) (a : X → G) (p : P.Total) :
    (mapTotal P Q f a p).coord = a p.base * p.coord := rfl

theorem mapTotal_equivariant (f : X → Y) (a : X → G) (p : P.Total) (g : G) :
    mapTotal P Q f a ⟨p.base, p.coord * g⟩ =
      ⟨(mapTotal P Q f a p).base, (mapTotal P Q f a p).coord * g⟩ := by
  simp only [mapTotal, mul_assoc]

theorem mapTotal_injective (f : X → Y) : Function.Injective (mapTotal P Q f) := by
  intro a b h
  funext x
  simpa only [mapTotal, mul_one] using congrArg Total.coord (congrFun h ⟨x, 1⟩)

variable {f : X → Y}

theorem continuous_mapTotal_iff (hf : Continuous f) (a : X → G) :
    Continuous (mapTotal P Q f a) ↔ Intertwines P Q f a := by
  constructor
  · intro h x
    have hv : ∀ᶠ p in 𝓝 (mapTotal P Q f a ⟨x, 1⟩), Q.chart (f x) p.base * a x = p.coord := by
      change ∀ᶠ p in 𝓝 (⟨f x, a x * 1⟩ : Q.Total), Q.chart (f x) p.base * a x = p.coord
      rw [mul_one, Q.nhds_total, eventually_map]
      exact Eventually.of_forall fun _ => rfl
    have hu := (h.tendsto ⟨x, 1⟩).eventually hv
    rw [P.nhds_total, eventually_map] at hu
    simpa only [mapTotal, mul_one] using hu
  · intro h
    rw [continuous_iff_continuousAt]
    rintro ⟨x, c⟩
    change Tendsto (mapTotal P Q f a) (𝓝 (⟨x, c⟩ : P.Total)) (𝓝 (⟨f x, a x * c⟩ : Q.Total))
    rw [P.nhds_total, Q.nhds_total, tendsto_map'_iff]
    refine (tendsto_map.comp (hf.tendsto x)).congr' ?_
    filter_upwards [h x] with y hy
    simp only [Function.comp_apply, mapTotal, ← mul_assoc, hy]

/-- Continuity on the base follows by composing locally with a sheet. -/
theorem continuous_of_total (φ : P.Total → Q.Total) (hc : Continuous φ)
    (hb : ∀ p, (φ p).base = f p.base) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have h := (Q.continuous_base.comp hc).continuousAt.comp (P.sheet_continuousAt x 1)
  exact h.congr (Eventually.of_forall fun y => hb (P.sheet x 1 y))

theorem existsUnique_mapTotal (φ : P.Total → Q.Total) (hc : Continuous φ)
    (hb : ∀ p, (φ p).base = f p.base)
    (he : ∀ (p : P.Total) (g : G), φ ⟨p.base, p.coord * g⟩ = ⟨(φ p).base, (φ p).coord * g⟩) :
    ∃! a : X → G, Intertwines P Q f a ∧ mapTotal P Q f a = φ := by
  let a : X → G := fun x => (φ ⟨x, 1⟩).coord
  have h : mapTotal P Q f a = φ := by
    funext p
    have t := he ⟨p.base, 1⟩ p.coord
    rw [hb] at t
    simpa only [mapTotal, a, one_mul] using t.symm
  refine ⟨a, ⟨?_, h⟩, fun b hb' => mapTotal_injective P Q f (hb'.2.trans h.symm)⟩
  apply (continuous_mapTotal_iff P Q (continuous_of_total P Q φ hc hb) a).mp
  rwa [h]

end Wormholes.Spatial.Germ.LocalSystem
