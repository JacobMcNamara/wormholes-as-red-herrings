module

public import Wormholes.PinCCollarIso
public import Wormholes.PinCCoframeProduct

/-!
# The sign of time and translation of a coupled strip

The time coordinate of a change determines its sign whenever the base
has a point. In product coordinates the other component is determined
by the restriction to time zero, for either sign. Thus every admissible
time translation is carried to the corresponding signed translation.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarIso

open CategoryTheory Collar

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] Collar.normedE Collar.spaceE Collar.normedA
  Collar.spaceA Collar.topologyH Collar.topologyM Collar.charted

variable {d : Axis L} {X Y : Collar.{r,l,u,v,m,j,a} V L b}
  (f : CollarIso d X Y)

/-- True records reversal of the time coordinate. On an empty strip
both signs describe the same map. -/
def HasTimeSign (ε : Bool) : Prop :=
  ∀ x : X.Total, (f.map x).proj.1.val = if ε then -x.proj.1.val else x.proj.1.val

theorem ofTimePreserving_timeSign (d : Axis L) (p : X ⟶ Y) : (ofTimePreserving d p).HasTimeSign false := by
  intro x
  exact congrArg (fun t => t.1.val) (product_map p x)

theorem ofReflection_timeSign (d : Axis L) (p : X.conjugateDual ⟶ Y) :
    (ofReflection d p).HasTimeSign true := by
  intro x
  exact congrArg (fun t => t.1.val) (product_map p (d.reflection X x))

theorem exists_timeSign : ∃ ε, f.HasTimeSign ε := by
  rcases f.normalForm with ⟨p,rfl⟩ | ⟨p,rfl⟩
  · exact ⟨false,ofTimePreserving_timeSign d p⟩
  · exact ⟨true,ofReflection_timeSign d p⟩

theorem timeSign_unique (hne : Nonempty X.Base) {ε δ : Bool}
    (hε : f.HasTimeSign ε) (hδ : f.HasTimeSign δ) : ε = δ := by
  obtain ⟨z⟩ := hne
  obtain ⟨t,ht,hb⟩ := exists_between X.tube.width
  let x : X.Total := ⟨(⟨t,(neg_lt_zero.mpr X.tube.width).trans ht,hb⟩,z),(1 : pinC V)⟩
  have he : (if ε then -t else t) = (if δ then -t else t) := (hε x).symm.trans (hδ x)
  cases ε <;> cases δ
  · rfl
  · exact (ht.ne' (neg_eq_self.mp he.symm)).elim
  · exact (ht.ne' (neg_eq_self.mp he)).elim
  · rfl

theorem timeSign_unique_iff : (∃! ε, f.HasTimeSign ε) ↔ Nonempty X.Base := by
  constructor
  · intro h
    by_contra he
    have ha (ε : Bool) : f.HasTimeSign ε := fun x => (he ⟨x.proj.2⟩).elim
    exact Bool.false_ne_true (h.unique (ha false) (ha true))
  · intro hne
    obtain ⟨ε,hε⟩ := f.exists_timeSign
    exact ⟨ε,hε,fun _ hδ => f.timeSign_unique hne hδ hε⟩

theorem product_snd (x : X.Total) :
    (Y.product (f.map x)).2 = (Y.product (f.map (X.center (X.product x).2))).2 := by
  rcases f.normalForm with ⟨p,rfl⟩ | ⟨p,rfl⟩
  · change (Y.product (p.map x)).2 = (Y.product (p.map (X.center (X.product x).2))).2
    rw [product_map, product_map, product_center]
  · refine (congrArg Prod.snd (product_map p (d.reflection X x))).trans (Eq.trans ?_
      (congrArg Prod.snd (product_map p (d.reflection X (X.center (X.product x).2)))).symm)
    refine congrArg (onZero p) ?_
    change (X.product (d.reflection X x)).2 =
      (X.product (d.reflection X (X.center (X.product x).2))).2
    rw [Axis.reflection, reflect, product, X.tube.product_reflect, X.tube.product_reflect,
      center, X.tube.product_center]

variable {ε : Bool} (hε : f.HasTimeSign ε)

include hε in
theorem product_signed (x : X.Total) :
    Y.product (f.map x) = (if ε then Tube.negateTime b x.proj.1 else x.proj.1,
      (Y.product (f.map (X.center (X.product x).2))).2) := by
  refine Prod.ext (Subtype.ext ?_) (f.product_snd x)
  cases ε <;> exact hε x

local notation "τ" => X.tube.shift X.base X.hb
local notation "σ" => Y.tube.shift Y.base Y.hb

include hε in
theorem shift_source (t : ℝ) (x : X.Total) :
    x ∈ (τ t).source ↔ f.map x ∈ (σ (if ε then -t else t)).source := by
  rw [TimeDependentCoframes.shift_source, TimeDependentCoframes.shift_source, hε x]
  cases ε
  · rfl
  · change x.proj.1.val + t ∈ Set.Ioo (-b) b ↔ -x.proj.1.val + -t ∈ Set.Ioo (-b) b
    rw [← neg_add, Set.mem_Ioo, Set.mem_Ioo, neg_lt_neg_iff, neg_lt, and_comm]

include hε in
theorem map_shift (t : ℝ) (x : X.Total) (hx : x ∈ (τ t).source) :
    f.map (τ t x) = σ (if ε then -t else t) (f.map x) := by
  apply Y.product.injective
  refine Prod.ext (Subtype.ext ?_) ?_
  · change (f.map (τ t x)).proj.1.val = (σ (if ε then -t else t) (f.map x)).proj.1.val
    rw [hε, TimeDependentCoframes.shift_time _ _ _ t x hx,
      TimeDependentCoframes.shift_time _ _ _ _ _ ((f.shift_source hε t x).mp hx), hε]
    cases ε
    · rfl
    · exact neg_add _ _
  · rw [product, TimeDependentCoframes.product_shift]
    change (Y.product (f.map (τ t x))).2 = (Y.product (f.map x)).2
    rw [f.product_snd (τ t x), f.product_snd x, product, product, TimeDependentCoframes.product_shift]

theorem exists_signed_translation :
    ∃ ε : Bool, f.HasTimeSign ε ∧ ∀ (t : ℝ) (x : X.Total),
      (x ∈ (τ t).source ↔ f.map x ∈ (σ (if ε then -t else t)).source) ∧
      (x ∈ (τ t).source → f.map (τ t x) = σ (if ε then -t else t) (f.map x)) := by
  obtain ⟨δ,hδ⟩ := f.exists_timeSign
  exact ⟨δ,hδ,fun t x => ⟨f.shift_source hδ t x,f.map_shift hδ t x⟩⟩

end Wormholes.PinPlus.PinC.CollarIso
