module

public import Mathlib

/-!
# Equal-trace star subalgebras are graphs

For a star subalgebra of a product of two finite matrix algebras,
equality of the coordinate traces makes its first projection injective.
Consequently it is the graph of a star algebra homomorphism on the
image of that projection.
-/

@[expose] public noncomputable section

namespace Wormholes

open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A star subalgebra of paired square matrices with equal coordinate
traces is the graph of a star algebra homomorphism. -/
theorem trace_graph
    (B : StarSubalgebra ℂ (Matrix ι ι ℂ × Matrix κ κ ℂ))
    (ht : ∀ z ∈ B, z.1.trace = z.2.trace) :
    ∃ (D : StarSubalgebra ℂ (Matrix ι ι ℂ))
      (φ : D →⋆ₐ[ℂ] Matrix κ κ ℂ),
      ∀ (x : Matrix ι ι ℂ) (y : Matrix κ κ ℂ),
        (x, y) ∈ B ↔ ∃ h : x ∈ D, φ ⟨x, h⟩ = y := by
  let f : B →⋆ₐ[ℂ] Matrix ι ι ℂ :=
    (StarAlgHom.fst ℂ (Matrix ι ι ℂ) (Matrix κ κ ℂ)).comp B.subtype
  let g : B →⋆ₐ[ℂ] Matrix κ κ ℂ :=
    (StarAlgHom.snd ℂ (Matrix ι ι ℂ) (Matrix κ κ ℂ)).comp B.subtype
  have hker : ∀ z : B, f z = 0 → z = 0 := by
    intro z hz
    have hx : z.val.1 = 0 := hz
    have htrace := ht (star z.val * z.val) (B.mul_mem (B.star_mem' z.property) z.property)
    change (star z.val.1 * z.val.1).trace = (star z.val.2 * z.val.2).trace at htrace
    rw [hx, mul_zero, Matrix.trace_zero] at htrace
    have hy : z.val.2 = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htrace.symm
    exact Subtype.ext (Prod.ext hx hy)
  have hf : Function.Injective f := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hker (u - v)
    rw [map_sub, huv, sub_self]
  let e : B ≃⋆ₐ[ℂ] f.range := StarAlgEquiv.ofInjective f hf
  let φ : f.range →⋆ₐ[ℂ] Matrix κ κ ℂ := g.comp e.symm.toStarAlgHom
  refine ⟨f.range, φ, ?_⟩
  intro x y
  constructor
  · intro hxy
    let z : B := ⟨(x, y), hxy⟩
    have hx : x ∈ f.range := ⟨z, rfl⟩
    refine ⟨hx, ?_⟩
    change g (e.symm ⟨x, hx⟩) = y
    have he : e z = ⟨x, hx⟩ := rfl
    rw [← he, e.symm_apply_apply]
    rfl
  · rintro ⟨hx, hy⟩
    let z : B := e.symm ⟨x, hx⟩
    have hx' : z.val.1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    have hy' : z.val.2 = y := hy
    have hz : z.val = (x, y) := Prod.ext hx' hy'
    exact hz ▸ z.property

end Wormholes
