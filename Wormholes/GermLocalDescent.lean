module

public import Wormholes.GermLocalPair

/-!
# Descent for a discrete principal bundle

Change coordinates on the right piece so that the two identifications
of the common bundle agree on the intersection. This only changes
the fiber coordinates used to describe the bundle. Gluing the
resulting frames keeps the original maps on both incoming pieces.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.ClosedPair

open Filter
open scoped Topology

open Set
universe u v w a b
variable {D : Type u} {A : Type v} {B : Type a} {Q : Type b}
  [TopologicalSpace D] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q]
  {f : D → A} {g : D → B} {i : A → Q} {j : B → Q}
variable {G : Type w} [Group G]

variable {S : LocalSystem G D} {L : LocalSystem G A} {R : LocalSystem G B}
  {a : D → G} {b : D → G}

theorem descent (h : ClosedPair f g i j)
    (ha : S.Intertwines L f a) (hb : S.Intertwines R g b) :
    ∃ (W : LocalSystem G Q) (l : A → G) (r : B → G),
      L.Intertwines W i l ∧ R.Intertwines W j r ∧ ∀ d, l (f d) * a d = r (g d) * b d := by
  let r := Function.extend g (fun d => a d * (b d)⁻¹) (fun _ => 1)
  have hr (d : D) : r (g d) * b d = a d := by
    rw [show r (g d) = a d * (b d)⁻¹ from h.second.injective.extend_apply _ _ _,
      inv_mul_cancel_right]
  have hs : S.Intertwines (R.reframe r) g a := by
    have hk := hb.comp (R.reframe_map r) h.second.continuous
    rw [show (fun x => r (g x) * b x) = a from funext hr] at hk
    exact hk
  have he (d : D) : ∀ᶠ y in 𝓝 d, L.chart (f d) (f y) = (R.reframe r).chart (g d) (g y) := by
    filter_upwards [ha d,hs d] with y hl hu
    exact mul_right_cancel (hl.trans hu.symm)
  obtain ⟨W,hl,hu⟩ := h.glue_system L (R.reframe r) he
  refine ⟨W,fun _ => 1,r,?_,?_,fun d => (one_mul _).trans (hr d).symm⟩
  · intro x
    filter_upwards [hl x] with y hy
    rw [hy,mul_one,one_mul]
  · intro x
    filter_upwards [hu x,R.reframe_map r x] with y hy he
    rw [hy]
    exact he

end Wormholes.Spatial.Germ.ClosedPair
