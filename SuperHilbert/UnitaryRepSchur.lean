module

public import SuperHilbert.UnitaryRep
import SuperHilbert.SpectralScalar
import SuperHilbert.OrthogonalIntertwiners

/-!
# Schur's lemma for strongly continuous unitary representations

An irreducible representation is nonzero and has no proper nonzero
closed invariant subspace. The kernel of a bounded intertwiner is
closed and invariant. Thus two disjoint continuous functions of a
self-adjoint endomorphism cannot both be nonzero. This forces the
endomorphism to be scalar. The converse follows by projecting onto
an invariant closed subspace. Neither argument requires compactness,
finite dimension or separability.
-/

@[expose] public section

open CategoryTheory
open scoped ComplexStarModule

namespace SuperHilbert.UnitaryRep

universe h
variable {G : Type*} [Group G] [TopologicalSpace G] {X Y : UnitaryRep.{h} G}

/-- Irreducibility in the Hilbert space sense. -/
def Irreducible (X : UnitaryRep.{h} G) : Prop :=
  Nontrivial X.space ∧ ∀ K : Submodule ℂ X.space, IsClosed (K : Set X.space) →
    (∀ g x, x ∈ K → X.ρ g x ∈ K) → K = ⊥ ∨ K = ⊤

theorem id_ne_zero_iff_nontrivial (X : UnitaryRep.{h} G) :
    (𝟙 X : X ⟶ X) ≠ 0 ↔ Nontrivial X.space := by
  constructor
  · intro h
    by_contra! hs
    exact h (Subtype.ext (ContinuousLinearMap.ext fun _ => hs.elim _ _))
  · intro hn h
    obtain ⟨x,hx⟩ := exists_ne (0 : X.space)
    exact hx (congrArg (fun f : X ⟶ X => f.val x) h)

/-- The only possible kernel of a nonzero intertwiner out of an
irreducible representation is zero. -/
theorem Irreducible.kernel {T : X.space →L[ℂ] Y.space} (h : X.Irreducible)
    (hT : T ∈ intertwiners X Y) (hne : T ≠ 0) : T.ker = ⊥ := by
  have hK (g : G) (x : X.space) (hx : x ∈ T.ker) : X.ρ g x ∈ T.ker := by
    change T x = 0 at hx
    change T (X.ρ g x) = 0
    rw [hT g x, hx, map_zero]
  rcases h.2 T.ker T.isClosed_ker hK with hk | hk
  · exact hk
  · exact (hne (ContinuousLinearMap.ext fun x => show x ∈ T.ker by rw [hk]; exact trivial)).elim

theorem cfc_mem_intertwiners {T : X.space →L[ℂ] X.space}
    (hT : T ∈ intertwiners X X) (f : ℝ → ℝ) : cfc f T ∈ intertwiners X X := by
  intro g x
  have hc : Commute T (X.ρ g : X.space →L[ℂ] X.space) := ContinuousLinearMap.ext (hT g)
  exact DFunLike.congr_fun (hc.cfc_real f).eq x

theorem Irreducible.scalar_of_selfAdjoint (h : X.Irreducible) {T : X.space →L[ℂ] X.space}
    (hT : T ∈ intertwiners X X) (hs : IsSelfAdjoint T) :
    ∃ c : ℂ, T = c • (1 : X.space →L[ℂ] X.space) := by
  have hd (f g : ℝ → ℝ) (hz : cfc f T * cfc g T = 0) :
      cfc f T = 0 ∨ cfc g T = 0 := by
    by_cases hf : cfc f T = 0
    · exact Or.inl hf
    right
    have hk := h.kernel (Y := X) (cfc_mem_intertwiners hT f) hf
    apply ContinuousLinearMap.ext
    intro x
    have hx : cfc g T x ∈ (cfc f T).ker := DFunLike.congr_fun hz x
    rw [hk] at hx
    exact hx
  obtain ⟨r,hr⟩ := scalar_of_disjoint_cfc T hs hd
  exact ⟨r, hr.trans (by rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul])⟩

/-- Schur's scalar endomorphism lemma for arbitrary Hilbert dimension. -/
theorem Irreducible.scalar (h : X.Irreducible) (f : X ⟶ X) :
    ∃ c : ℂ, f = c • 𝟙 X := by
  let T : X.space →L[ℂ] X.space := f.val
  have ht : T ∈ intertwiners X X := f.property
  have ha : star T ∈ intertwiners X X := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact adjoint_intertwines T ht
  have hr : (ℜ T : X.space →L[ℂ] X.space) ∈ intertwiners X X := by
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact (intertwiners X X).smul_mem _ ((intertwiners X X).add_mem ht ha)
  have hi : (ℑ T : X.space →L[ℂ] X.space) ∈ intertwiners X X := by
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact (intertwiners X X).smul_mem _ ((intertwiners X X).smul_mem _
      ((intertwiners X X).sub_mem ht ha))
  obtain ⟨r,hr'⟩ := h.scalar_of_selfAdjoint hr (ℜ T).property
  obtain ⟨s,hs'⟩ := h.scalar_of_selfAdjoint hi (ℑ T).property
  refine ⟨r + Complex.I * s, Subtype.ext ?_⟩
  change T = (r + Complex.I * s) • (1 : X.space →L[ℂ] X.space)
  exact (realPart_add_I_smul_imaginaryPart T).symm.trans
    (by rw [hr', hs', smul_smul, add_smul])

theorem irreducible_of_scalar (hn : Nontrivial X.space) (hs : ∀ f : X ⟶ X, ∃ c : ℂ, f = c • 𝟙 X) :
    X.Irreducible := by
  refine ⟨hn, ?_⟩
  intro K hk hi
  let : CompleteSpace K := hk.completeSpace_coe
  let p : X ⟶ X := ⟨K.starProjection, starProjection_intertwines X.ρ K hi⟩
  obtain ⟨c,hc⟩ := hs p
  have he (x : X.space) : K.starProjection x = c • x :=
    congrArg (fun f : X ⟶ X => f.val x) hc
  by_cases hc0 : c = 0
  · left
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    exact (Submodule.starProjection_eq_self_iff.mpr hx).symm.trans
      ((he x).trans (by rw [hc0, zero_smul]))
  · right
    apply top_unique
    intro x _
    have hy := K.starProjection_apply_mem (c⁻¹ • x)
    rwa [he, smul_inv_smul₀ hc0] at hy

theorem irreducible_iff_nontrivial_scalar (X : UnitaryRep.{h} G) :
    X.Irreducible ↔ Nontrivial X.space ∧ ∀ f : X ⟶ X, ∃ c : ℂ, f = c • 𝟙 X :=
  ⟨fun h => ⟨h.1,h.scalar⟩, fun h => irreducible_of_scalar h.1 h.2⟩

theorem irreducible_iff_scalar (X : UnitaryRep.{h} G) :
    X.Irreducible ↔ (𝟙 X : X ⟶ X) ≠ 0 ∧ ∀ f : X ⟶ X, ∃ c : ℂ, f = c • 𝟙 X := by
  rw [id_ne_zero_iff_nontrivial, irreducible_iff_nontrivial_scalar]

end SuperHilbert.UnitaryRep
