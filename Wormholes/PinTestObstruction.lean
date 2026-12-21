module

public import Wormholes.PinTestRealization

/-!
# The positive interval data exclude a local strictly involutive 𝒯̂
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open PinPoint
namespace Test

variable {H : Point → Type*} [∀ X, NormedAddCommGroup (H X)] [∀ X, InnerProductSpace ℂ (H X)]
  {G K : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

namespace Realization
variable (𝒵 : Realization H G K)

theorem ket_norm : ‖𝒵.ket 1‖ = 1 := by
  have h := norm_sq_eq_re_inner (𝕜 := ℂ) (𝒵.ket 1)
  rw [𝒵.overlap, gram] at h
  simp only [Units.val_one, Int.cast_one, mul_one] at h
  change ‖𝒵.ket 1‖ ^ 2 = 1 at h
  nlinarith [norm_nonneg (𝒵.ket 1)]

theorem ket_ne : 𝒵.ket 1 ≠ 0 := by
  have h := 𝒵.ket_norm
  rintro e
  rw [e, norm_zero] at h
  exact zero_ne_one h

theorem coefficient :
    ∃ (i : Bool) (a : H positivePoint) (b : H (bar positivePoint)),
      (𝒵.grade positivePoint).Homogeneous i a ∧ (𝒵.grade (bar positivePoint)).Homogeneous i b ∧
      inner ℂ (𝒵.pair.pure a b) (𝒵.ket 1) ≠ 0 := by
  by_contra! h
  have hh {i j : Bool} {a : H positivePoint} {b : H (bar positivePoint)}
      (ha : (𝒵.grade positivePoint).Homogeneous i a) (hb : (𝒵.grade (bar positivePoint)).Homogeneous j b) :
      inner ℂ (𝒵.pair.pure a b) (𝒵.ket 1) = 0 := by
    by_cases he : i = j
    · subst j
      exact h i a b ha hb
    apply 𝒵.pairGrade.inner_eq_zero_of_ne (𝒵.graded ha hb) (𝒵.even _)
    cases i <;> cases j <;> first | exact (he rfl).elim | decide
  have hz : innerSL ℂ (𝒵.ket 1) = 0 := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr 𝒵.pair.pure_dense)
    rintro _ ⟨x,y,rfl⟩
    change inner ℂ (𝒵.ket 1) (𝒵.pair.pure x y) = 0
    apply inner_eq_zero_symm.mp
    rw [← (𝒵.grade positivePoint).components_sum x, ← (𝒵.grade (bar positivePoint)).components_sum y]
    simp only [map_add, add_apply, inner_add_left]
    simp only [hh ((𝒵.grade positivePoint).homogeneous_component _ _)
      ((𝒵.grade (bar positivePoint)).homogeneous_component _ _), add_zero]
  exact 𝒵.ket_ne (inner_self_eq_zero.mp (DFunLike.congr_fun hz (𝒵.ket 1)))

theorem line : Module.finrank ℂ (H positivePoint) = 1 ∧ ∀ x, 𝒵.map (twist positivePoint) x = -x := by
  obtain ⟨i,a,b,ha,hb,hab⟩ := 𝒵.coefficient
  obtain ⟨x,hx,hspan⟩ := exists_unit_spanning_of_exchange 𝒵.pair.pure 𝒵.pair.pure_inner
    𝒵.triple.pure 𝒵.triple.pure_inner 𝒵.reversal (𝒵.ket 1) 𝒵.ket_norm
    (fun x y => (𝒵.contraction x y).trans (by rw [path_identity, 𝒵.ident]))
    a b _ hab (𝒵.reversal_pure ha hb)
  have hfirst : inner ℂ (𝒵.ket 1) (𝒵.first (𝒵.ket 1)) = -1 := by
    rw [𝒵.first_cup 1 (-1) (twist_first 1), 𝒵.overlap, gram]
    simp
  have htw := twist_eq_neg_of_spanning 𝒵.pair.pure 𝒵.pair.pure_dense
    (𝒵.map (twist positivePoint)) 𝒵.first 𝒵.first_pure (𝒵.ket 1) 𝒵.ket_norm hfirst x hspan
  constructor
  · refine finrank_eq_one_iff'.mpr ⟨x, ?_, fun y => ?_⟩
    · intro h
      rw [h, norm_zero] at hx
      exact zero_ne_one hx
    · obtain ⟨c,h⟩ := hspan y
      exact ⟨c,h.symm⟩
  · intro y
    obtain ⟨c,rfl⟩ := hspan y
    rw [map_smul, htw, smul_neg]

theorem no_naturalAntiunitary : ¬ 𝒵.HasAntiunitaryWithPrescribedSquare := by
  rintro ⟨T,V,hn,hi⟩
  obtain ⟨hd,ht⟩ := 𝒵.line
  refine no_involutive_reflection_on_line hd (𝒵.map (PinPoint.reflection positivePoint))
    (𝒵.map (barIso (PinPoint.reflection positivePoint)))
    (LinearIsometryEquiv.refl ℂ (H positivePoint)) T V hn hi ?_
  intro x
  rw [← 𝒵.comp, reflection_square]
  exact ht x

end Realization

end Test
end Wormholes.PinPair
