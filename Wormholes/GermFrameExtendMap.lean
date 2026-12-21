module

public import Wormholes.GermFrameCoherent
public import Wormholes.GermCompactLocal
public import Wormholes.GermCompactPaste

/-!
# Extension and uniqueness of fiber maps over compact sets

A map on the support specifies its germ wherever the two systems
are defined. The local formula is forced by the point value.
We use a closed compact refinement to patch these formulas and
keep the prescribed values on the entire distinguished subset.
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

def AgreesOn (K : Set X) (a b : X → G) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ K → a y = b y

theorem extend_at (hc : Coherent c x) (hd : Coherent d x)
    (e : ∀ᶠ y in 𝓝 x, y ∈ K → d x y * a x = a y * c x y) :
    ∃ b : X → G, ∀ᶠ y in 𝓝 x, Matches c d b y ∧ AgreesOn K b a y := by
  let b := fun y => d x y * a x * (c x y)⁻¹
  have h : Matches c d b x := by
    apply Eventually.of_forall
    intro y
    simp only [b,hc.1,hd.1,one_mul,inv_one,mul_one,inv_mul_cancel_right]
  have p : AgreesOn K b a x := by
    filter_upwards [e] with y hy
    intro k
    dsimp only [b]
    rw [hy k,mul_inv_cancel_right]
  exact ⟨b,(h.eventually hc hd).and (Eventually.eventually_nhds p)⟩

variable [T2Space X] [RegularSpace X]

theorem extend_matches (hk : IsCompact A) (s : A ⊆ K)
    (hc : ∀ x ∈ A, Coherent c x) (hd : ∀ x ∈ A, Coherent d x)
    (e : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, y ∈ K → d x y * a x = a y * c x y) :
    ∃ b : X → G, EqOn b a K ∧ ∀ x ∈ A, Matches c d b x := by
  let p := fun U : Set X => ∃ b : X → G, ∀ x ∈ U, Matches c d b x ∧ AgreesOn K b a x
  have H : p A := by
    refine compact_local_of_eventually hk p ⟨a,fun _ h => (notMem_empty _ h).elim⟩ ?_ ?_ ?_
    · rintro U V hu _ ku kv ⟨l,hl⟩ ⟨r,hr⟩
      have he (x) (hx : x ∈ U ∩ V) : l =ᶠ[𝓝 x] r := by
        have h := s (hu hx.1)
        have el := (hl x hx.1).2
        have er := (hr x hx.2).2
        exact (hl x hx.1).1.unique (hr x hx.2).1
          (((Eventually.self_of_nhds el) h).trans ((Eventually.self_of_nhds er) h).symm)
      obtain ⟨m,ml,mr⟩ := paste_equal ku kv l r he
      refine ⟨m,?_⟩
      rintro x (hx|hx)
      · refine ⟨(hl x hx).1.congr (ml x hx).symm,?_⟩
        filter_upwards [ml x hx,(hl x hx).2] with y hy k
        exact fun h => hy.trans (k h)
      · refine ⟨(hr x hx).1.congr (mr x hx).symm,?_⟩
        filter_upwards [mr x hx,(hr x hx).2] with y hy k
        exact fun h => hy.trans (k h)
    · rintro _ _ sub ⟨l,hl⟩
      exact ⟨l,fun x hx => hl x (sub hx)⟩
    · intro x hx
      obtain ⟨l,hl⟩ := extend_at (hc x hx) (hd x hx) (e x hx)
      exact ⟨_,hl,l,fun _ h => h.2⟩
  obtain ⟨b,hb⟩ := H
  classical
  let r := fun y => if y ∈ K then a y else b y
  refine ⟨r,fun y hy => ite_eq_left hy,?_⟩
  intro x hx
  apply (hb x hx).1.congr
  filter_upwards [(hb x hx).2] with y hy
  dsimp only [r]
  split
  · exact hy ‹y ∈ K›
  · rfl

end Wormholes.Spatial.Germ.FrameGerm
