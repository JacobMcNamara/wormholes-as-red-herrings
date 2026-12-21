module

public import Wormholes.GermLocalSystem
public import Mathlib.Topology.Maps.Basic

/-!
# Pullback, composition and change of fiber coordinates

The coordinate at a point is a torsor coordinate. An equivariant
map therefore acts by left multiplication, including for a
noncommutative structure group.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.LocalSystem

open Filter
open scoped Topology

open Set
universe u v w a b
variable {G : Type w} [Group G] {X : Type u} {Y : Type v} {Z : Type a}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

variable {P : LocalSystem G X} {Q : LocalSystem G Y} {R : LocalSystem G Z}
  {f : X → Y} {g : Y → Z} {a : X → G} {b : Y → G}

def pull (Q : LocalSystem G Y) (f : X → Y) (hf : Continuous f) : LocalSystem G X where
  chart x y := Q.chart (f x) (f y)
  self x := Q.self (f x)
  local_comp x := ((hf.tendsto x).eventually (Q.local_comp (f x))).mono
    fun y h => (hf.tendsto y).eventually h

theorem pull_map (Q : LocalSystem G Y) (f : X → Y) (hf : Continuous f) :
    (Q.pull f hf).Intertwines Q f (fun _ => 1) := by
  intro x
  exact Eventually.of_forall fun y => (mul_one _).trans (one_mul _).symm

theorem identity (P : LocalSystem G X) : P.Intertwines P id (fun _ => 1) :=
  fun _ => Eventually.of_forall fun _ => (mul_one _).trans (one_mul _).symm

theorem Intertwines.comp (ha : P.Intertwines Q f a) (hb : Q.Intertwines R g b)
    (hf : Continuous f) : P.Intertwines R (g ∘ f) (fun x => b (f x) * a x) := by
  intro x
  filter_upwards [ha x,(hf.tendsto x).eventually (hb (f x))] with y h k
  dsimp only [Function.comp_apply]
  rw [← mul_assoc,k,mul_assoc,h,mul_assoc]

def reframe (Q : LocalSystem G Y) (b : Y → G) : LocalSystem G Y where
  chart y z := b z * Q.chart y z * (b y)⁻¹
  self y := by rw [Q.self,mul_one,mul_inv_cancel]
  local_comp x := by
    filter_upwards [Q.local_comp x] with y hy
    filter_upwards [hy] with z hz
    simp only [mul_assoc,inv_mul_cancel_left]
    rw [← mul_assoc (Q.chart y z),hz]

theorem reframe_map (Q : LocalSystem G Y) (b : Y → G) :
    Q.Intertwines (Q.reframe b) id b := by
  intro x
  apply Eventually.of_forall
  intro y
  change b y * Q.chart x y * (b x)⁻¹ * b x = _
  rw [inv_mul_cancel_right]

theorem Intertwines.descend {W : LocalSystem G Z} {t : X → Z} {c : X → G}
    (ha : P.Intertwines Q f a) (hc : P.Intertwines W t c) {k : Y → Z}
    (e : ∀ x, k (f x) = t x) (d : ∀ x, b (f x) * a x = c x) (x : X) :
    ∀ᶠ y in 𝓝 x, W.chart (k (f x)) (k (f y)) * b (f x) = b (f y) * Q.chart (f x) (f y) := by
  filter_upwards [ha x,hc x] with y h l
  apply mul_right_cancel (b := a x)
  rw [mul_assoc,d,e,e,l,mul_assoc,h,← mul_assoc,d]

end Wormholes.Spatial.Germ.LocalSystem
