module

public import WStar.Completion
public import TauCeti.Analysis.InnerProductSpace.Category
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# W*-Cauchy completeness of Hilbert spaces

Use the ordinary Hilbert direct sum in the same universe as the
summands. Every self-adjoint idempotent splits by the inclusion
of the range of its orthogonal projection.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace WStar.Hilbert

universe v

variable {ι : Type v} (X : ι → HilbertCat.{0,v} ℂ)

abbrev sum := HilbertCat.of ℂ (lp (fun i => (X i : Type v)) 2)

def inclusion (i : ι) : X i ⟶ sum X :=
  lp.singleContinuousLinearMap ℂ (fun j => (X j : Type v)) 2 i

theorem dagger_inclusion (i : ι) (x : sum X) :
    dagger (inclusion X i) x = (x : lp (fun j => (X j : Type v)) 2) i := by
  apply ext_inner_left ℂ
  intro y
  change inner ℂ y (ContinuousLinearMap.adjoint (inclusion X i) x) = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact lp.inner_single_left (𝕜 := ℂ) i y x

theorem orthogonalSum : IsOrthogonalSum (inclusion X) where
  isometry i := by
    apply ContinuousLinearMap.ext
    intro x
    change dagger (inclusion X i) (inclusion X i x) = x
    rw [dagger_inclusion]
    exact lp.single_apply_self _ _ _
  orthogonal {i j} hij := by
    apply ContinuousLinearMap.ext
    intro x
    change dagger (inclusion X j) (inclusion X i x) = 0
    rw [dagger_inclusion]
    exact lp.single_apply_ne _ _ _ hij.symm
  hom_ext {Z f g} h := by
    apply dagger_inj.mp
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    have e := congrArg dagger (h i)
    rw [dagger_comp, dagger_comp] at e
    have he := congrArg (fun k : Z ⟶ X i => k x) e
    change dagger (inclusion X i) (dagger f x) = dagger (inclusion X i) (dagger g x) at he
    rw [dagger_inclusion, dagger_inclusion] at he
    exact he

theorem splits {Y : HilbertCat.{0,v} ℂ} (p : Y ⟶ Y) (hi : p ≫ p = p) (hs : dagger p = p) :
    ∃ (V : HilbertCat.{0,v} ℂ) (i : V ⟶ Y), i ≫ dagger i = 𝟙 V ∧ dagger i ≫ i = p := by
  have hp : IsStarProjection (ConcreteCategory.hom p) := ⟨hi, hs⟩
  let K := (ConcreteCategory.hom p).range
  let : CompleteSpace K :=
    (ContinuousLinearMap.IsIdempotentElem.isClosed_range hp.isIdempotentElem).completeSpace_coe
  obtain ⟨_, hk⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
  refine ⟨HilbertCat.of ℂ K, K.subtypeL, ?_, ?_⟩
  · change (ContinuousLinearMap.adjoint K.subtypeL).comp K.subtypeL = ContinuousLinearMap.id ℂ K
    rw [K.adjoint_subtypeL]
    exact ContinuousLinearMap.ext K.orthogonalProjectionOnto_mem_subspace_eq_self
  · change K.subtypeL.comp (ContinuousLinearMap.adjoint K.subtypeL) = p
    rw [K.adjoint_subtypeL]
    exact hk.symm

theorem isCauchyComplete : IsCauchyComplete.{v} (HilbertCat.{0,v} ℂ) where
  sums _ Y := ⟨sum Y, inclusion Y, orthogonalSum Y⟩
  splits := splits

end WStar.Hilbert
