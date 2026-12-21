module

public import Wormholes.PinCLabels
public import Wormholes.PinPlusFrameSign
public import Mathlib.Algebra.Torsor.Defs

/-!
# The Spinᶜ reduction of a Pinᶜ bundle

The preimage of the determinant-one frames consists of even Pin
elements with a circle coordinate modulo the shared central sign.
The joint projection restricts to a double cover. Each oriented
fiber carries the principal right action of this subgroup.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

open CliffordAlgebra

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

def frameDet : (V ≃ₗᵢ[ℝ] V) →* ℝ where
  toFun f := LinearMap.det f.toLinearMap
  map_one' := LinearMap.det_id
  map_mul' f g := LinearMap.det_comp f.toLinearMap g.toLinearMap

/-- The subgroup SO(V) × U(1) of the joint frame and line group. -/
def specialFrames : Subgroup ((V ≃ₗᵢ[ℝ] V) × Circle) :=
  ((frameDet V).comp (MonoidHom.fst _ _)).ker

omit [FiniteDimensional ℝ V] in
theorem mem_specialFrames (f : V ≃ₗᵢ[ℝ] V) (z : Circle) :
    (f, z) ∈ specialFrames V ↔ LinearMap.det f.toLinearMap = 1 := Iff.rfl

variable [Nontrivial V]

def spinC : Subgroup (pinC V) := (specialFrames V).comap (project V)

def spinCProject : spinC V →* specialFrames V where
  toFun x := ⟨project V x.val, x.property⟩
  map_one' := Subtype.ext (map_one (project V))
  map_mul' x y := Subtype.ext (map_mul (project V) x.val y.val)

variable {V}

theorem mem_spinC (x : pinC V) :
    x ∈ spinC V ↔ LinearMap.det (frame V x).toLinearMap = 1 := Iff.rfl

omit [Nontrivial V] [FiniteDimensional ℝ V] in
private theorem even_of_fixed (x : CliffordAlgebra (form V)) (h : involute x = x) :
    x ∈ evenOdd (form V) 0 := by
  have hx : x ∈ evenOdd (form V) 0 ⊔ evenOdd (form V) 1 := by
    rw [(evenOdd_isCompl (form V)).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, involute_eq_of_mem_even hu, involute_eq_of_mem_odd hv] at h
  have h₂ : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (add_left_cancel h).symm
  rw [(smul_eq_zero.mp h₂).resolve_left (by norm_num), add_zero]
  exact hu

theorem mk_mem_spinC_iff (p : pinPlus V) (z : Circle) :
    mk V (p, z) ∈ spinC V ↔ p.val ∈ evenOdd (form V) 0 := by
  rw [mem_spinC, frame_mk]
  have hi := involute_det p
  constructor
  · intro h
    rw [h, one_smul] at hi
    exact even_of_fixed _ hi
  · intro h
    rcases orthogonal_det_cases (pinProjection V p) with hd | hd
    · exact hd
    · rw [involute_eq_of_mem_even h, hd, neg_one_smul] at hi
      have hp : pinDeck V * p = p := Subtype.ext ((pinDeck_mul p).trans hi.symm)
      exact (pinDeck_ne_one (mul_right_cancel (hp.trans (one_mul p).symm))).elim

theorem mem_spinC_iff (x : pinC V) :
    x ∈ spinC V ↔ ∃ (p : pinPlus V) (z : Circle),
      p.val ∈ evenOdd (form V) 0 ∧ mk V (p, z) = x := by
  constructor
  · obtain ⟨⟨p, z⟩, rfl⟩ := mk_surjective x
    exact fun h => ⟨p, z, (mk_mem_spinC_iff p z).mp h, rfl⟩
  · rintro ⟨p, z, h, rfl⟩
    exact (mk_mem_spinC_iff p z).mpr h

theorem spinCProject_surjective : Function.Surjective (spinCProject V) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := project_surjective y
  exact ⟨⟨x, hy⟩, rfl⟩

theorem spinCProject_covering : IsCoveringMap (spinCProject V) :=
  project_covering.restrictPreimage (specialFrames V : Set ((V ≃ₗᵢ[ℝ] V) × Circle))

def spinCDeck (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] : spinC V :=
  ⟨deck V, by
    rw [mem_spinC, frame_deck]
    exact LinearMap.det_id⟩

theorem spinCDeck_ne_one : spinCDeck V ≠ 1 :=
  fun h => deck_ne_one (congrArg Subtype.val h)

theorem spinCProject_kernel (x : spinC V) :
    spinCProject V x = 1 ↔ x = 1 ∨ x = spinCDeck V := by
  rw [← Subtype.val_inj, ← Subtype.val_inj (a := x), ← Subtype.val_inj (a := x)]
  exact project_kernel x.val

theorem spinCProject_fiber (x y : spinC V) :
    spinCProject V x = spinCProject V y ↔ x = y ∨ x = spinCDeck V * y := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, spinCProject_kernel,
    mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  {ChartIndex : Type*} {cover : ChartIndex → Set M}
  (cocycle : Cocycle cover (pinC V)) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x,
    x ∈ cover (base x))
  (hc : ∀ i j, ContinuousOn (cocycle.transition i j) (cover i ∩ cover j))
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (cocycle.map (frame V)) DetLine)

local notation "bundleCore" => cocycle.core ho base hb hc
local notation "bundleAction" => cocycle.act ho base hb hc
local notation "Y" => oriented cocycle ho base hb hc unitVector

theorem oriented_act_det (p : (bundleCore).TotalSpace) (hp : p ∈ Y unitDet) (k : pinC V) :
    LinearMap.det (frame V (show pinC V from (bundleAction p k).snd)).toLinearMap • unitVector =
      LinearMap.det (frame V k).toLinearMap • unitDet.coord (base p.proj) p.proj := by
  let g := (show pinC V from p.snd)
  change LinearMap.det (frame V g).toLinearMap • unitVector = _ at hp
  change LinearMap.det (frame V (g * k)).toLinearMap • unitVector = _
  rw [map_mul, ← hp, ← mul_smul, mul_comm, ← LinearMap.det_comp]
  rfl

theorem oriented_act_negative (p : (bundleCore).TotalSpace) (hp : p ∈ Y unitDet) (k : pinC V)
    (hk : LinearMap.det (frame V k).toLinearMap = -1) : bundleAction p k ∈ Y unitDet.opposite := by
  have he := oriented_act_det cocycle ho base hb hc unitVector unitDet p hp k
  rw [hk, neg_one_smul] at he
  exact he

theorem oriented_act_iff (p : (bundleCore).TotalSpace) (hp : p ∈ Y unitDet) (k : pinC V) :
    bundleAction p k ∈ Y unitDet ↔ k ∈ spinC V := by
  rw [mem_spinC]
  rcases orthogonal_det_cases (frame V k) with h | h
  · have he := oriented_act_det cocycle ho base hb hc unitVector unitDet p hp k
    rw [h, one_smul] at he
    exact iff_of_true he h
  · have hq := oriented_act_negative cocycle ho base hb hc unitVector unitDet p hp k h
    exact iff_of_false (fun hw => Set.disjoint_left.mp
      (oriented_disjoint cocycle ho base hb hc unitVector unitDet) hw hq) (by rw [h]; norm_num)

theorem oriented_transitive (p q : (bundleCore).TotalSpace) (hp : p ∈ Y unitDet) (hq : q ∈ Y unitDet)
    (he : p.proj = q.proj) : ∃! k : spinC V, bundleAction p k.val = q := by
  obtain ⟨k, hk, hu⟩ := cocycle.existsUnique_act ho base hb hc p q he
  have hs : k ∈ spinC V := (oriented_act_iff cocycle ho base hb hc unitVector unitDet p hp k).mp (hk.symm ▸ hq)
  exact ⟨⟨k, hs⟩, hk, fun z hz => Subtype.ext (hu z.val hz)⟩

include hd hL in
theorem oriented_surjective (x : M) : ∃ p ∈ Y unitDet, p.proj = x := by
  let p : (bundleCore).TotalSpace := ⟨x, (1 : pinC V)⟩
  rcases oriented_cases cocycle ho base hb hc unitVector hd hL unitDet p with hp | hp
  · exact ⟨p, hp, rfl⟩
  · obtain ⟨v, hv⟩ := exists_norm_eq V (show (0 : ℝ) ≤ 1 by norm_num)
    let k := incl V (reflectionLift v hv)
    have hk : LinearMap.det (frame V k).toLinearMap = -1 := by
      rw [show frame V k = _ from frame_incl _, pinProjection_reflection, hyperplane_det v hv]
    have hq := oriented_act_negative cocycle ho base hb hc unitVector unitDet.opposite p hp k hk
    rw [UnitDetSection.opposite_twice] at hq
    exact ⟨bundleAction p k, hq, rfl⟩

def orientedFiber (x : M) := {p : (bundleCore).TotalSpace // p ∈ Y unitDet ∧ p.proj = x}

variable (x : M)

local notation "T" => orientedFiber cocycle ho base hb hc unitVector unitDet x

include hd hL in
theorem orientedFiber_nonempty : Nonempty (T) := by
  obtain ⟨p, hp, he⟩ := oriented_surjective cocycle ho base hb hc unitVector hd hL unitDet x
  exact ⟨⟨p, hp, he⟩⟩

def fiberAct (p : T) (k : spinC V) : T :=
  ⟨bundleAction p.val k.val, (oriented_act_iff cocycle ho base hb hc unitVector unitDet p.val p.property.1
    k.val).mpr k.property,
    p.property.2⟩

local notation "R" => fiberAct cocycle ho base hb hc unitVector unitDet x

theorem fiberAct_one (p : T) : R p 1 = p :=
  Subtype.ext (cocycle.act_one ho base hb hc p.val)

theorem fiberAct_mul (p : T) (k h : spinC V) : R (R p k) h = R p (k * h) :=
  Subtype.ext (cocycle.act_mul ho base hb hc p.val k.val h.val)

theorem fiber_transitive (p q : T) : ∃! k : spinC V, R p k = q := by
  obtain ⟨k, hk, hu⟩ := oriented_transitive cocycle ho base hb hc unitVector unitDet p.val q.val
    p.property.1 q.property.1 (p.property.2.trans q.property.2.symm)
  exact ⟨k, Subtype.ext hk, fun z hz => hu z (congrArg Subtype.val hz)⟩

theorem fiber_free (p : T) : Function.Injective (R p) :=
  fun _ _ h => (fiber_transitive cocycle ho base hb hc unitVector unitDet x p _).unique h rfl

/-- A right action is a left action of the opposite group. Division
selects the unique element carrying one point to the other. -/
@[instance_reducible] def fiberTorsor : Torsor (spinC V)ᵐᵒᵖ (T) where
  nonempty := orientedFiber_nonempty cocycle ho base hb hc unitVector hd hL unitDet x
  smul g p := R p g.unop
  one_smul := fiberAct_one cocycle ho base hb hc unitVector unitDet x
  mul_smul g h p := (fiberAct_mul cocycle ho base hb hc unitVector unitDet x p h.unop g.unop).symm
  sdiv q p := MulOpposite.op (fiber_transitive cocycle ho base hb hc unitVector unitDet x p q).choose
  sdiv_smul' q p := (fiber_transitive cocycle ho base hb hc unitVector unitDet x p q).choose_spec.1
  smul_sdiv' g p := congrArg MulOpposite.op
    ((fiber_transitive cocycle ho base hb hc unitVector unitDet x p (R p g.unop)).choose_spec.2 g.unop rfl).symm

end Wormholes.PinPlus.PinC
