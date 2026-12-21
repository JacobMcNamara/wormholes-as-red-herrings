module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Hilbert ranges of projections

The fixed vectors of a bounded endomorphism form a closed subspace. For an
idempotent this is its range, and for a self-adjoint idempotent the retraction
is the adjoint of the inclusion. Compression is defined on all bounded maps.
On maps supported by the projections it is restriction and preserves norms.
-/

@[expose] public noncomputable section

namespace Wormholes

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  (p : H →L[ℂ] H) (q : K →L[ℂ] K) (r : L →L[ℂ] L)

/-- The closed subspace of fixed vectors of the given operator. -/
def projSpace : Submodule ℂ H := (p - ContinuousLinearMap.id ℂ H).ker

@[simp]
theorem mem_projSpace (x : H) : x ∈ projSpace p ↔ p x = x := by
  simp [projSpace, sub_eq_zero]

theorem isClosed_projSpace : IsClosed (projSpace p : Set H) :=
  (p - ContinuousLinearMap.id ℂ H).isClosed_ker

instance projSpace_completeSpace [CompleteSpace H] : CompleteSpace (projSpace p) :=
  IsClosed.completeSpace_coe (hs := isClosed_projSpace p)

theorem projSpace_eq_range (hp : p.comp p = p) : projSpace p = p.range := by
  apply Submodule.ext
  intro x
  rw [mem_projSpace, LinearMap.mem_range]
  constructor
  · exact fun hx => ⟨x, hx⟩
  · rintro ⟨y, rfl⟩
    exact DFunLike.congr_fun hp y

/-- Canonical isometric inclusion of the projected space. -/
def projInclusion : projSpace p →L[ℂ] H := (projSpace p).subtypeL

@[simp]
theorem projInclusion_apply (x : projSpace p) : projInclusion p x = x := rfl

@[simp]
theorem projSpace_fixed (x : projSpace p) : p x = x :=
  (mem_projSpace p x).mp x.property

theorem projInclusion_norm_le : ‖projInclusion p‖ ≤ 1 :=
  (projSpace p).norm_subtypeL_le

/-- An idempotent with codomain restricted to its range. -/
def projRetract (hp : p.comp p = p) : H →L[ℂ] projSpace p :=
  p.codRestrict (projSpace p) fun x => (mem_projSpace p _).mpr (DFunLike.congr_fun hp x)

@[simp]
theorem projRetract_apply (hp : p.comp p = p) (x : H) :
    (projRetract p hp x : H) = p x := rfl

@[simp]
theorem projInclusion_comp_projRetract (hp : p.comp p = p) :
    (projInclusion p).comp (projRetract p hp) = p := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

@[simp]
theorem projRetract_comp_projInclusion (hp : p.comp p = p) :
    (projRetract p hp).comp (projInclusion p) = ContinuousLinearMap.id ℂ (projSpace p) := by
  apply ContinuousLinearMap.ext
  intro x
  exact Subtype.ext (projSpace_fixed p x)

section Retraction

variable [CompleteSpace H]

theorem projRetract_adjoint (hp : p.comp p = p) (hsa : p.adjoint = p) :
    (projRetract p hp).adjoint = projInclusion p := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  change inner ℂ (x : H) y = inner ℂ (x : H) (p y)
  rw [← ContinuousLinearMap.adjoint_inner_left, hsa, projSpace_fixed]

theorem projInclusion_adjoint (hp : p.comp p = p) (hsa : p.adjoint = p) :
    (projInclusion p).adjoint = projRetract p hp := by
  rw [← projRetract_adjoint p hp hsa, ContinuousLinearMap.adjoint_adjoint]

theorem projRetract_norm_le (hp : p.comp p = p) (hsa : p.adjoint = p) :
    ‖projRetract p hp‖ ≤ 1 := by
  rw [← projInclusion_adjoint p hp hsa, LinearIsometryEquiv.norm_map]
  exact projInclusion_norm_le p

@[simp]
theorem projInclusion_adjoint_apply (x : projSpace p) :
    (projInclusion p).adjoint (x : H) = x := by
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

end Retraction

variable [CompleteSpace K] [CompleteSpace L]

/-- Compression of operators, linear and continuous in the operator. -/
def projRestrict : (H →L[ℂ] K) →L[ℂ] (projSpace p →L[ℂ] projSpace q) :=
  ((projInclusion q).adjoint.postcomp (projSpace p)).comp ((projInclusion p).precomp K)

theorem projRestrict_eq (f : H →L[ℂ] K) :
    projRestrict p q f = (projInclusion q).adjoint.comp (f.comp (projInclusion p)) := rfl

/-- When the image of `f` lies in the target subspace, compression is
ordinary restriction. -/
theorem projRestrict_apply (f : H →L[ℂ] K) (hqf : q.comp f = f) (x : projSpace p) :
    (projRestrict p q f x : K) = f x := by
  let y : projSpace q := ⟨f x, (mem_projSpace q _).mpr (DFunLike.congr_fun hqf (x : H))⟩
  exact congrArg Subtype.val (projInclusion_adjoint_apply q y)

theorem projInclusion_comp_projRestrict (f : H →L[ℂ] K) (hqf : q.comp f = f) :
    (projInclusion q).comp (projRestrict p q f) = f.comp (projInclusion p) :=
  ContinuousLinearMap.ext (projRestrict_apply p q f hqf)

/-- It suffices that the first arrow lands in the intermediate subspace. -/
theorem projRestrict_comp (f : H →L[ℂ] K) (g : K →L[ℂ] L) (hqf : q.comp f = f) :
    projRestrict p r (g.comp f) = (projRestrict q r g).comp (projRestrict p q f) := by
  apply ContinuousLinearMap.ext
  intro x
  change (projInclusion r).adjoint (g (f x)) =
    (projInclusion r).adjoint (g (projRestrict p q f x))
  rw [projRestrict_apply p q f hqf]

theorem projRestrict_zero : projRestrict p q 0 = 0 :=
  map_zero _

theorem projRestrict_add (f g : H →L[ℂ] K) :
    projRestrict p q (f + g) = projRestrict p q f + projRestrict p q g :=
  map_add _ _ _

theorem projRestrict_smul (c : ℂ) (f : H →L[ℂ] K) :
    projRestrict p q (c • f) = c • projRestrict p q f :=
  map_smul _ _ _

theorem projRestrict_norm_le (f : H →L[ℂ] K) : ‖projRestrict p q f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hq : ‖(projInclusion q).adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact projInclusion_norm_le q
  apply ((projInclusion q).adjoint.le_of_opNorm_le hq (f x)).trans
  rw [one_mul]
  exact f.le_opNorm (x : H)

variable [CompleteSpace H]

theorem projRestrict_id :
    projRestrict p p (ContinuousLinearMap.id ℂ H) = ContinuousLinearMap.id ℂ (projSpace p) :=
  ContinuousLinearMap.ext (projInclusion_adjoint_apply p)

/-- The identity of the corner restricts to the actual identity. -/
theorem projRestrict_self :
    projRestrict p p p = ContinuousLinearMap.id ℂ (projSpace p) := by
  apply ContinuousLinearMap.ext
  intro x
  change (projInclusion p).adjoint (p x) = x
  rw [projSpace_fixed, projInclusion_adjoint_apply]

theorem projRestrict_adjoint (f : H →L[ℂ] K) :
    projRestrict q p f.adjoint = (projRestrict p q f).adjoint := by
  simp only [projRestrict_eq, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

omit [CompleteSpace H] in
/-- Both support equations recover the original operator from its restriction. -/
theorem projRestrict_recover (f : H →L[ℂ] K) (hp : p.comp p = p)
    (hfp : f.comp p = f) (hqf : q.comp f = f) :
    (projInclusion q).comp ((projRestrict p q f).comp (projRetract p hp)) = f := by
  rw [← ContinuousLinearMap.comp_assoc, projInclusion_comp_projRestrict p q f hqf,
    ContinuousLinearMap.comp_assoc, projInclusion_comp_projRetract, hfp]

/-- Restriction is isometric on supported operators, including zero subspaces. -/
theorem projRestrict_norm (f : H →L[ℂ] K) (hp : p.comp p = p) (hsa : p.adjoint = p)
    (hfp : f.comp p = f) (hqf : q.comp f = f) :
    ‖projRestrict p q f‖ = ‖f‖ := by
  apply le_antisymm (projRestrict_norm_le p q f)
  apply f.opNorm_le_bound (norm_nonneg (projRestrict p q f))
  intro x
  have hx : ‖projRetract p hp x‖ ≤ ‖x‖ := by
    simpa only [one_mul] using
      (projRetract p hp).le_of_opNorm_le (projRetract_norm_le p hp hsa) x
  have h := (projRestrict p q f).le_opNorm_of_le hx
  rw [← Submodule.norm_coe, projRestrict_apply p q f hqf, projRetract_apply,
    ← ContinuousLinearMap.comp_apply, hfp] at h
  exact h

end Wormholes
