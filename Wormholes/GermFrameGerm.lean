module

public import Wormholes.GermLocalAction

/-!
# Local systems and bundle maps defined on a neighborhood

Only the germs of the rows of the chart function matter. We use
functions defined on the whole ambient space and record explicitly
the points at which they give local frames or maps of frames.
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

def Coherent (c : X → X → G) (x : X) : Prop :=
  c x x = 1 ∧ ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, c y z * c x y = c x z

def Matches (c d : X → X → G) (a : X → G) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, d x y * a x = a y * c x y

def Rows (c d : X → X → G) (x : X) : Prop := c x =ᶠ[𝓝 x] d x

theorem Coherent.system (P : LocalSystem G X) (x : X) : Coherent P.chart x :=
  ⟨P.self x,P.local_comp x⟩

theorem Matches.unique (h : Matches c d a x) (k : Matches c d b x) (e : a x = b x) :
    a =ᶠ[𝓝 x] b := by
  filter_upwards [h,k] with y hy ky
  rw [e,ky] at hy
  exact mul_right_cancel hy.symm

theorem Matches.congr (h : Matches c d a x) (e : a =ᶠ[𝓝 x] b) : Matches c d b x := by
  filter_upwards [h,e] with y hy ey
  rwa [← ey,← e.self_of_nhds]

omit [Group G] in
theorem Rows.symm (h : Rows c d x) : Rows d c x := EventuallyEq.symm h

end Wormholes.Spatial.Germ.FrameGerm
