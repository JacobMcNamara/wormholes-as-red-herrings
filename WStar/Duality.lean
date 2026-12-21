module

public import WStar.NormalTest
public import WStar.WeakCompact

/-!
# A specified Banach predual and normal maps

An isometric realization as a dual induces a linear equivalence with
the weak-star dual, with no change to the original norm topology.
-/

@[expose] public noncomputable section

namespace WStar

open Filter
open scoped Topology
universe w w' w''

/-- A chosen predual. The original space may already have its own topology. -/
structure Duality (A : Type*) [AddCommGroup A] [Module ℂ A] [Norm A] where
  pre : Type w
  [normed : NormedAddCommGroup pre]
  [space : NormedSpace ℂ pre]
  [complete : CompleteSpace pre]
  eval : A ≃ₗ[ℂ] StrongDual ℂ pre
  norm_eval : ∀ x, ‖eval x‖ = ‖x‖

attribute [instance] Duality.normed Duality.space Duality.complete

namespace Duality

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [Norm A]
  [AddCommGroup B] [Module ℂ B] [Norm B] (e : Duality.{w} A) (d : Duality.{w'} B)

def weak : A ≃ₗ[ℂ] WeakDual ℂ e.pre := e.eval.trans StrongDual.toWeakDual

@[simp] theorem norm_weak (x : A) : ‖(e.weak x).toStrongDual‖ = ‖x‖ := e.norm_eval x

@[simp] theorem norm_symm (φ : WeakDual ℂ e.pre) : ‖e.weak.symm φ‖ = ‖φ.toStrongDual‖ := by
  rw [← e.norm_weak (e.weak.symm φ), LinearEquiv.apply_symm_apply]

theorem cluster {α : Type*} {l : Filter α} [l.NeBot] {g : α → A} {M : ℝ}
    (h : ∀ᶠ i in l, ‖g i‖ ≤ M) :
    ∃ x : A, ‖x‖ ≤ M ∧ MapClusterPt (e.weak x) l (fun i => e.weak (g i)) :=
  exists_weak_mapClusterPt_of_frequently e.eval e.norm_eval g l h.frequently

/-- Weak-star continuity with respect to two given preduals. -/
def Normal (f : A → B) : Prop :=
  Continuous fun φ => d.weak (f (e.weak.symm φ))

variable {e d} {f : A → B} {α : Type*}

theorem Normal.tendsto (hf : e.Normal d f) {l : Filter α} {g : α → A} {x : A}
    (h : Tendsto (fun t => e.weak (g t)) l (𝓝 (e.weak x))) :
    Tendsto (fun t => d.weak (f (g t))) l (𝓝 (d.weak (f x))) := by
  unfold Normal at hf
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    (hf.tendsto (e.weak x)).comp h

theorem Normal.cluster (hf : e.Normal d f) {l : Filter α} {g : α → A} {x : A}
    (h : MapClusterPt (e.weak x) l (fun t => e.weak (g t))) :
    MapClusterPt (d.weak (f x)) l (fun t => d.weak (f (g t))) := by
  unfold Normal at hf
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    h.continuousAt_comp hf.continuousAt

theorem Normal.comp {C : Type*} [AddCommGroup C] [Module ℂ C] [Norm C]
    {c : Duality C} {g : B → C} (hg : d.Normal c g) (hf : e.Normal d f) :
    e.Normal c (g ∘ f) := by
  unfold Normal at *
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using hg.comp hf

variable (e d)

/-- The separating-family criterion in the chosen dual coordinates. -/
theorem normal_of_family {ι : Type*} {C : ι → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module ℂ (C i)] [∀ i, Norm (C i)]
    (c : ∀ i, Duality.{w''} (C i)) (L : A →ₗ[ℂ] B) {M : ℝ} (hL : ∀ x, ‖L x‖ ≤ M * ‖x‖)
    (p : ∀ i, B →ₗ[ℂ] C i) (hp : ∀ i, d.Normal (c i) (p i))
    (hsep : ∀ y, (∀ i, p i y = 0) → y = 0)
    (h : ∀ i, e.Normal (c i) (fun x => p i (L x))) : e.Normal d L := by
  let T := d.weak.toLinearMap ∘ₗ L ∘ₗ e.weak.symm.toLinearMap
  let P (i : ι) : WeakDual ℂ d.pre →L[ℂ] WeakDual ℂ (c i).pre :=
    ⟨(c i).weak.toLinearMap ∘ₗ p i ∘ₗ d.weak.symm.toLinearMap, hp i⟩
  apply weakDual_continuous_of_family T (M := M) _ P
  · intro φ hφ
    apply d.weak.symm.injective
    rw [map_zero]
    apply hsep
    intro i
    exact (map_eq_zero_iff (c i).weak (c i).weak.injective).mp (hφ i)
  · intro i
    change Continuous fun x => (c i).weak (p i (d.weak.symm (d.weak (L (e.weak.symm x)))))
    simp only [LinearEquiv.symm_apply_apply]
    exact h i
  · intro φ
    change ‖(d.weak (L (e.weak.symm φ))).toStrongDual‖ ≤ _
    rw [norm_weak, ← e.norm_symm]
    exact hL _

section Normed
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (a : Duality X)

theorem continuous_weak : Continuous a.weak := by
  let j : X ≃ₗᵢ[ℂ] StrongDual ℂ a.pre := ⟨a.eval, a.norm_eval⟩
  exact NormedSpace.Dual.toWeakDual_continuous.comp j.continuous

end Normed
end Duality
end WStar
