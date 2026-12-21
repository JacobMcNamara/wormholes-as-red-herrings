module

public import Wormholes.GermCylinderRegion

/-!
# Extending a local semigroup on the positive ray

Only finite subdivisions are used. If the original interval already
lies in the chart, the local semigroup law undoes any number of
bisections. The same uniqueness then holds for longer intervals.
There is no unit and no operation at time zero.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open Filter Set
open scoped Topology

universe u
variable {α : Type u} {s t : ℝ}


theorem induction_half (p : ℝ → Prop) (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t)
    (step : ∀ t, 0 < t → p (t/2) → p t) : ∀ t, 0 < t → p t := by
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have aux (n : ℕ) : ∀ t : ℝ, 0 < t → t / 2 ^ n < δ → p t := by
    induction n with
    | zero =>
      intro t ht he
      exact hd ⟨ht,by simpa using he⟩
    | succ n ih =>
      intro t ht he
      apply step t ht
      apply ih _ (half_pos ht)
      rwa [div_div,← pow_succ']
  intro t ht
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t / δ) (one_lt_two : (1 : ℝ) < 2)
  exact aux n t ht ((div_lt_iff₀ (pow_pos zero_lt_two n)).mpr
    ((div_lt_iff₀' (show 0 < δ from hδ)).mp hn))

structure LocalProduct (α : Type u) where
  mul : α → α → α
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  valid : ℝ → Prop
  small : ∀ᶠ t in 𝓝[>] (0 : ℝ), valid t
  mono : ∀ {s t}, valid t → 0 < s → s ≤ t → valid s
  part : ∀ t, valid t → α
  append : ∀ {s t} (hs : valid s) (ht : valid t) (h : valid (s+t)),
    part (s+t) h = mul (part s hs) (part t ht)

namespace LocalProduct
variable (a : LocalProduct α)

inductive Built : ℝ → α → Prop
  | direct (t : ℝ) (h : a.valid t) : Built t (a.part t h)
  | double (t : ℝ) (ht : 0 < t) {x} : Built (t/2) x → Built t (a.mul x x)

theorem halves (h : a.valid t) (k : a.valid (t/2)) :
    a.part t h = a.mul (a.part _ k) (a.part _ k) := by
  have e : ∀ u (hu : a.valid u), u = t → a.part u hu = a.part t h := by
    rintro _ _ rfl
    rfl
  have hk : a.valid (t/2+t/2) := (add_halves t).symm ▸ h
  exact (e _ hk (add_halves t)).symm.trans (a.append k k hk)

theorem built_agree {x : α} (hx : a.Built t x) (h : a.valid t) : x = a.part t h := by
  induction hx with
  | direct => rfl
  | double s hs _ ih =>
    have k := a.mono h (half_pos hs) (half_le_self hs.le)
    rw [ih k]
    exact (a.halves h k).symm

theorem direct_unique (h : a.valid t) : ∃! x, a.Built t x :=
  ⟨_,.direct t h,fun _ hx => a.built_agree hx h⟩

theorem unique (ht : 0 < t) : ∃! x, a.Built t x := by
  refine induction_half (fun s => ∃! x, a.Built s x)
    (a.small.mono fun _ h => a.direct_unique h) ?_ t ht
  rintro s hs ⟨x,hx,hu⟩
  refine ⟨_,.double s hs hx,?_⟩
  intro y hy
  cases hy with
  | direct _ h => exact (a.built_agree (.double _ hs hx) h).symm
  | double _ _ hy' => rw [hu _ hy']

def value (t : ℝ) (ht : 0 < t) : α := (a.unique ht).choose

theorem built (ht : 0 < t) : a.Built t (a.value t ht) := (a.unique ht).choose_spec.1

theorem agrees (ht : 0 < t) (h : a.valid t) : a.value t ht = a.part t h :=
  a.built_agree (a.built ht) h

theorem double (ht : 0 < t) : a.value t ht =
    a.mul (a.value (t/2) (half_pos ht)) (a.value (t/2) (half_pos ht)) :=
  (a.unique ht).unique (a.built ht) (.double t ht (a.built (half_pos ht)))

end LocalProduct
end Wormholes.Source
