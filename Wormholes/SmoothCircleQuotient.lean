module

public import Mathlib

/-!
# A simple loop is a topological circle

A loop with no identifications except its two endpoints induces a homeomorphism
from its range to the circle of period one.
-/

public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology

def simpleLoopHomeomorph {M : Type*} [TopologicalSpace M] [T2Space M] {x : M}
    (γ : Path x x)
    (hγ : ∀ s t : unitInterval, γ s = γ t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    Set.range γ ≃ₜ AddCircle (1 : ℝ) := by
  let e : Set.Icc (0 : ℝ) (0 + 1) ≃ₜ unitInterval := Homeomorph.setCongr (by simp)
  let l : Set.Icc (0 : ℝ) (0 + 1) := ⟨0, by constructor <;> norm_num⟩
  let r : Set.Icc (0 : ℝ) (0 + 1) := ⟨0 + 1, by constructor <;> norm_num⟩
  have el : e l = 0 := by apply Subtype.ext; rfl
  have er : e r = 1 := by apply Subtype.ext; change (0 : ℝ) + 1 = 1; simp
  have hlr : AddCircle.EndpointIdent (1 : ℝ) 0 l r := .mk
  let f : Set.Icc (0 : ℝ) (0 + 1) → Set.range γ :=
    fun t ↦ ⟨γ (e t), ⟨e t, rfl⟩⟩
  have hf : Continuous f := (γ.continuous.comp e.continuous).subtype_mk _
  have hrel : ∀ s t, AddCircle.EndpointIdent (1 : ℝ) 0 s t → f s = f t := by
    rintro _ _ ⟨⟩
    change f l = f r
    apply Subtype.ext
    change γ (e l) = γ (e r)
    rw [el, er, γ.source, γ.target]
  let q : Quot (AddCircle.EndpointIdent (1 : ℝ) 0) → Set.range γ := Quot.lift f hrel
  have hqc : Continuous q := continuous_quot_lift hrel hf
  have hqi : Function.Injective q := by
    intro s t
    refine Quot.inductionOn s ?_
    intro a
    refine Quot.inductionOn t ?_
    intro b hab
    have hab' : γ (e a) = γ (e b) := congrArg Subtype.val hab
    rcases hγ (e a) (e b) hab' with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact congrArg (Quot.mk _) (e.injective h)
    · have ha' : a = l := e.injective (ha.trans el.symm)
      have hb' : b = r := e.injective (hb.trans er.symm)
      rw [ha', hb']
      exact Quot.sound hlr
    · have ha' : a = r := e.injective (ha.trans er.symm)
      have hb' : b = l := e.injective (hb.trans el.symm)
      rw [ha', hb']
      exact (Quot.sound hlr).symm
  have hqs : Function.Surjective q := by
    rintro ⟨z, t, rfl⟩
    refine ⟨Quot.mk _ (e.symm t), ?_⟩
    apply Subtype.ext
    change γ (e (e.symm t)) = γ t
    rw [e.apply_symm_apply]
  have hq : IsHomeomorph q := isHomeomorph_iff_continuous_bijective.mpr ⟨hqc, hqi, hqs⟩
  exact (hq.homeomorph q).symm.trans (AddCircle.homeoIccQuot (1 : ℝ) 0).symm

end Wormholes.SmoothOne
