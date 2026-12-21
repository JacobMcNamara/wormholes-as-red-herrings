module

public import Wormholes.GermLocalSystem
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Local systems of discrete principal bundles

A choice of one point per fiber need not be continuous. The germ of
the continuous section through each chosen point determines the chart
in these coordinates. Uniqueness of lifts yields the chart composition
law even when the structure group is noncommutative.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter Set
open scoped Topology

universe w u v

/-- A principal right bundle for a discrete group. Continuity of each
translation suffices since the group parameter is discrete. -/
structure LocalBundle (G : Type w) [Group G] (X : Type u) [TopologicalSpace X]
    (E : Type v) [TopologicalSpace E] where
  proj : E → X
  localHomeomorph : IsLocalHomeomorph proj
  surjective : Function.Surjective proj
  act : E → G → E
  act_one : ∀ e, act e 1 = e
  act_mul : ∀ e g h, act (act e g) h = act e (g * h)
  proj_act : ∀ e g, proj (act e g) = proj e
  act_continuous : ∀ g, Continuous (fun e => act e g)
  fiber_bijective : ∀ e, Function.Bijective
    (fun g => (⟨act e g, proj_act e g⟩ : {a // proj a = proj e}))

namespace LocalBundle

variable {G : Type w} [Group G] {X : Type u} [TopologicalSpace X]
  {E : Type v} [TopologicalSpace E] (B : LocalBundle G X E)

theorem continuous_proj : Continuous B.proj := B.localHomeomorph.continuous

abbrev Fiber (x : X) := {e // B.proj e = x}

theorem act_injective (e : E) : Function.Injective (B.act e) :=
  fun _ _ h => (B.fiber_bijective e).1 (Subtype.ext h)

/-- The orbit map based at any point identifies the group with its fiber. -/
def orbit {x : X} (e : B.Fiber x) : G ≃ B.Fiber x :=
  Equiv.ofBijective (fun g => ⟨B.act e.val g, (B.proj_act e.val g).trans e.property⟩) (by
    obtain ⟨e, rfl⟩ := e
    exact B.fiber_bijective e)

theorem orbit_apply {x : X} (e : B.Fiber x) (g : G) :
    (B.orbit e g).val = B.act e.val g := rfl

/-- Two continuous lifts with the same value and the same projection
germ coincide near the point. -/
theorem lift_unique {Y : Type*} [TopologicalSpace Y] {y : Y} {f g : Y → E}
    (hf : ContinuousAt f y) (hg : ContinuousAt g y) (e : f y = g y)
    (h : B.proj ∘ f =ᶠ[𝓝 y] B.proj ∘ g) : f =ᶠ[𝓝 y] g := by
  obtain ⟨U, ho, hu, hi⟩ := B.localHomeomorph.isLocallyInjective (f y)
  filter_upwards [hf.preimage_mem_nhds (ho.mem_nhds hu),
    hg.preimage_mem_nhds (ho.mem_nhds (e ▸ hu)), h] with z hz hz' he
  exact hi hz hz' he

section Coordinates

variable (s : ∀ x, B.Fiber x)

/-- The local section through the prescribed point, extended by the given
fiber choices outside the local inverse domain. -/
def sectionWith (x y : X) : B.Fiber y := by
  classical
  let a := B.localHomeomorph.localInverseAt (s x).val
  exact if h : y ∈ a.source then
    ⟨a y, B.localHomeomorph.apply_localInverseAt_of_mem h⟩ else s y

theorem sectionWith_eq {x y : X}
    (h : y ∈ (B.localHomeomorph.localInverseAt (s x).val).source) :
    (B.sectionWith s x y).val = B.localHomeomorph.localInverseAt (s x).val y := by
  unfold sectionWith
  dsimp only
  rw [dite_eq_left h]

private theorem section_source (x : X) : x ∈ (B.localHomeomorph.localInverseAt (s x).val).source :=
  Eq.mp (congrArg (fun y => y ∈ (B.localHomeomorph.localInverseAt (s x).val).source)
    (s x).property) B.localHomeomorph.apply_self_mem_localInverseAt_source

theorem sectionWith_self (x : X) : B.sectionWith s x x = s x := by
  apply Subtype.ext
  rw [B.sectionWith_eq s (B.section_source s x)]
  exact (congrArg (B.localHomeomorph.localInverseAt (s x).val) (s x).property.symm).trans
    B.localHomeomorph.localInverseAt_apply_self

theorem sectionWith_continuous (x : X) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (fun z => (B.sectionWith s x z).val) y := by
  let a := B.localHomeomorph.localInverseAt (s x).val
  filter_upwards [a.open_source.mem_nhds (B.section_source s x)] with y hy
  apply (a.continuousAt hy).congr
  filter_upwards [a.open_source.mem_nhds hy] with z hz
  exact (B.sectionWith_eq s hz).symm

/-- Coordinates of the local section based at `x` in the fiber at `y`. -/
def chartWith (x y : X) : G := (B.orbit (s y)).symm (B.sectionWith s x y)

theorem act_chartWith (x y : X) :
    B.act (s y).val (B.chartWith s x y) = (B.sectionWith s x y).val :=
  congrArg Subtype.val ((B.orbit (s y)).apply_symm_apply _)

theorem chartWith_self (x : X) : B.chartWith s x x = 1 := by
  apply B.act_injective (s x).val
  rw [B.act_chartWith, B.sectionWith_self, B.act_one]

theorem chartWith_comp (x : X) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, B.chartWith s y z * B.chartWith s x y = B.chartWith s x z := by
  filter_upwards [B.sectionWith_continuous s x] with y hy
  let f : X → E := fun z => B.act (B.sectionWith s y z).val (B.chartWith s x y)
  let g : X → E := fun z => (B.sectionWith s x z).val
  have hf : ContinuousAt f y := (B.act_continuous _).continuousAt.comp
    (B.sectionWith_continuous s y).self_of_nhds
  have he : f y = g y := by
    unfold f g
    rw [B.sectionWith_self, B.act_chartWith]
  have hp : B.proj ∘ f =ᶠ[𝓝 y] B.proj ∘ g :=
    Eventually.of_forall fun z =>
      ((B.proj_act _ _).trans (B.sectionWith s y z).property).trans
        (B.sectionWith s x z).property.symm
  filter_upwards [B.lift_unique hf hy he hp] with z hz
  apply B.act_injective (s z).val
  rw [← B.act_mul, B.act_chartWith, B.act_chartWith]
  exact hz

/-- The system for any specified family of fiber points. -/
def systemWith : LocalSystem G X where
  chart := B.chartWith s
  self := B.chartWith_self s
  local_comp := B.chartWith_comp s

end Coordinates

def point (x : X) : E := (B.surjective x).choose

theorem proj_point (x : X) : B.proj (B.point x) = x := (B.surjective x).choose_spec

def chosen (x : X) : B.Fiber x := ⟨B.point x, B.proj_point x⟩

def fiberEquiv (x : X) : G ≃ B.Fiber x := B.orbit (B.chosen x)

theorem fiberEquiv_apply (x : X) (g : G) : (B.fiberEquiv x g).val = B.act (B.point x) g := rfl

def system : LocalSystem G X := B.systemWith B.chosen

/-- The actual section germ represented by the chart of the chosen system. -/
def frame (x y : X) : E := B.act (B.point y) (B.system.chart x y)

theorem frame_self (x : X) : B.frame x x = B.point x := by
  rw [frame, B.system.self, B.act_one]

theorem proj_frame (x y : X) : B.proj (B.frame x y) = y :=
  (B.proj_act _ _).trans (B.proj_point y)

theorem eventually_continuousAt_frame (x : X) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (B.frame x) y := by
  have h : B.frame x = fun y => (B.sectionWith B.chosen x y).val :=
    funext (B.act_chartWith B.chosen x)
  rw [h]
  exact B.sectionWith_continuous B.chosen x

theorem continuousAt_frame (x : X) : ContinuousAt (B.frame x) x :=
  (B.eventually_continuousAt_frame x).self_of_nhds

end LocalBundle

end Wormholes.Spatial.Germ
