module

public import Wormholes.GermClosedPairGlue
public import Wormholes.GermLocalAction

/-!
# Gluing local frames across a closed pair

Each row of the transport function is only prescribed as a germ.
To check its compatibility at nearby points we need to test two
successive neighborhoods on the same piece. Closedness handles
points that lie in just one of the two pieces.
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

variable (h : ClosedPair f g i j)
include h

theorem eventually_twice {q : Q} {p : Q → Q → Prop}
    (hl : ∀ x, i x = q → ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, p (i y) (i z))
    (hr : ∀ x, j x = q → ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, p (j y) (j z)) :
    ∀ᶠ y in 𝓝 q, ∀ᶠ z in 𝓝 y, p y z := by
  filter_upwards [h.left.isClosedMap.eventually_nhds_fiber q hl,
    h.right.isClosedMap.eventually_nhds_fiber q hr] with y l r
  apply (h.eventually_iff y _).mpr
  constructor
  · rintro x rfl
    exact l x rfl
  · rintro x rfl
    exact r x rfl

theorem glue_chart (L : LocalSystem G A) (R : LocalSystem G B)
    (he : ∀ x, ∀ᶠ y in 𝓝 x, L.chart (f x) (f y) = R.chart (g x) (g y)) :
    ∃ c : Q → Q → G, (∀ x, ∀ᶠ y in 𝓝 x, c (i x) (i y) = L.chart x y) ∧
      (∀ x, ∀ᶠ y in 𝓝 x, c (j x) (j y) = R.chart x y) := by
  let a := Function.extend i L.chart (fun _ _ => 1)
  let b := Function.extend j R.chart (fun _ _ => 1)
  have ha (x) : a (i x) = L.chart x := h.left.injective.extend_apply _ _ _
  have hb (y) : b (j y) = R.chart y := h.right.injective.extend_apply _ _ _
  have H (q : Q) (d : D) (e : i (f d) = q) :
      ∀ᶠ z in 𝓝 d, a q (f z) = b q (g z) := by
    rw [← e,ha,h.comm,hb]
    exact he d
  let u := fun q => h.glue_near q (a q) (b q) (H q)
  refine ⟨fun q => (u q).choose,?_,?_⟩
  · intro x
    have p := (u (i x)).choose_spec.1 x rfl
    exact p.mono fun y hy => hy.trans (congrFun (ha x) y)
  · intro x
    have p := (u (j x)).choose_spec.2 x rfl
    exact p.mono fun y hy => hy.trans (congrFun (hb x) y)

theorem glue_system (L : LocalSystem G A) (R : LocalSystem G B)
    (he : ∀ x, ∀ᶠ y in 𝓝 x, L.chart (f x) (f y) = R.chart (g x) (g y)) :
    ∃ W : LocalSystem G Q, (∀ x, ∀ᶠ y in 𝓝 x, W.chart (i x) (i y) = L.chart x y) ∧
      (∀ x, ∀ᶠ y in 𝓝 x, W.chart (j x) (j y) = R.chart x y) := by
  obtain ⟨c,l,r⟩ := h.glue_chart L R he
  refine ⟨⟨c,?_,?_⟩,l,r⟩
  · intro q
    rcases h.cover q with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact (l x).self_of_nhds.trans (L.self x)
    · exact (r y).self_of_nhds.trans (R.self y)
  · intro q
    apply h.eventually_twice
    · rintro x rfl
      filter_upwards [L.local_comp x,l x,(l x).eventually_nhds] with y hy e k
      filter_upwards [hy,k,l y] with z hz p t
      rw [t,e,p,hz]
    · rintro x rfl
      filter_upwards [R.local_comp x,r x,(r x).eventually_nhds] with y hy e k
      filter_upwards [hy,k,r y] with z hz p t
      rw [t,e,p,hz]

end Wormholes.Spatial.Germ.ClosedPair
