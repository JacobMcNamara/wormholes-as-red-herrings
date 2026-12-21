module

public import Wormholes.TFDExpansion

/-!
# A single thermofield double determines its antiunitary

The positive cylinder is injective, even though in infinite dimension its
inverse need not be bounded. Only injectivity is needed here.
-/

@[expose] public noncomputable section

namespace Wormholes.HilbertPair

variable {E K L ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  (p : HilbertPair E K L) (J J' : E ≃ₗᵢ⋆[ℂ] K) (T : E →L[ℂ] E)
  (e : HilbertBasis ι ℂ E) (z : L)

theorem tfd_coefficient_of_sum (h : HasSum (fun i => p.pure (T (e i)) (J (e i))) z) (x y : E) :
    inner ℂ (p.pure y (J x)) z = inner ℂ y (T x) :=
  (h.mapL (innerSL ℂ (p.pure y (J x)))).unique (p.tfd_pairing J T e x y)

theorem tfd_unique_at (hi : Function.Injective T)
    (hJ : ∀ x y, inner ℂ (p.pure y (J x)) z = inner ℂ y (T x))
    (hJ' : ∀ x y, inner ℂ (p.pure y (J' x)) z = inner ℂ y (T x)) :
    J = J' := by
  apply LinearIsometryEquiv.ext
  intro x
  obtain ⟨x', hx⟩ := J'.surjective (J x)
  have he : x = x' := by
    apply hi
    apply ext_inner_left ℂ
    intro y
    rw [← hJ x y, ← hJ' x' y, hx]
  exact hx.symm.trans (congrArg J' he.symm)

theorem tfd_diagonal_iff [CompleteSpace L] (hi : Function.Injective T)
    (hJ : ∀ x y, inner ℂ (p.pure y (J x)) z = inner ℂ y (T x))
    (r : ι → ℂ) (hr : ∀ i, T (e i) = r i • e i) :
    HasSum (fun i => r i • p.pure (e i) (J' (e i))) z ↔ J' = J := by
  constructor
  · intro h
    refine p.tfd_unique_at J' J T z hi (p.tfd_coefficient_of_sum J' T e z ?_) hJ
    refine h.congr_fun fun i => ?_
    rw [hr, map_smul]
    rfl
  · rintro rfl
    exact p.tfd_diagonal J' T e z hJ r hr

end Wormholes.HilbertPair
