module

public import Wormholes.SliceDetection
public import Wormholes.FiniteComponents

/-!
# Expanding diagonal matrix coefficients as sums over μ

If a Hilbert–Schmidt projector fixes x ∈ ℋ̃_A, decompose x using
finitely many minimal projectors. Naturality makes the diagonal
matrix coefficient at x the sum of the coefficients of its components.
For each summand choose a unitary isomorphism with the representative
μ of its isomorphism class. Conjugating the natural transformation
by 𝒯̂ gives the corresponding expansion for 𝒯̂_A x.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.Realization

universe h h'

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
    (𝒵₂ : Realization.{h'} identities partitionFunction)

set_option synthInstance.maxHeartbeats 25000
set_option maxHeartbeats 800000

local instance expansionSpaceGroup : NormedAddCommGroup (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance expansionSpaceNormed : NormedSpace ℂ (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance expansionModule : Module ℂ (𝒵₁.NatSpace 𝒵₂) := Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)
local instance expansionMulAction : MulAction ℂ (𝒵₁.NatSpace 𝒵₂) :=
  (Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)).toDistribMulAction.toMulAction
local instance expansionEndGroup : NormedAddCommGroup (𝒵₁.EndNat 𝒵₂) := by infer_instance
local instance expansionEndAddMonoid : AddCommMonoid (𝒵₁.EndNat 𝒵₂) :=
  (expansionEndGroup 𝒵₁ 𝒵₂).toAddCommGroup.toAddCommMonoid
local instance expansionSpaceAddMonoid : AddCommMonoid (𝒵₁.NatSpace 𝒵₂) :=
  (expansionSpaceGroup 𝒵₁ 𝒵₂).toAddCommGroup.toAddCommMonoid

open EuclideanEvolution

/-- The diagonal matrix coefficients at ∅ detect a finite sum of commuting slices. -/
theorem slice_eq_sum_of_coefficients {I : Type*} [Fintype I]
    {A : Obj} (x : 𝒵₁.evolution.stateSpace A) (B : I → Obj) (v : ∀ i, 𝒵₁.evolution.stateSpace (B i))
    (hc : ∀ T : 𝒵₁.NatSpace 𝒵₁,
      inner ℂ x (T.val A x) = ∑ i, inner ℂ (v i) (T.val (B i) (v i))) :
    𝒵₁.slice 𝒵₁ x x = ∑ i, 𝒵₁.slice 𝒵₁ (v i) (v i) := by
  classical
  apply ContinuousLinearMap.ext
  intro T
  apply 𝒵₁.nat_ext 𝒵₁
  intro C z w
  have he := hc (𝒵₁.slice 𝒵₁ z w T)
  have hs (a : Obj) (b : 𝒵₁.evolution.stateSpace a) :
      inner ℂ b ((𝒵₁.slice 𝒵₁ z w T).val a b) =
        inner ℂ w ((𝒵₁.slice 𝒵₁ b b T).val C z) := by
    rw [← 𝒵₁.coefficientAtEmpty_slice]
    have e : 𝒵₁.slice 𝒵₁ b b (𝒵₁.slice 𝒵₁ z w T) = 𝒵₁.slice 𝒵₁ z w (𝒵₁.slice 𝒵₁ b b T) :=
      DFunLike.congr_fun (𝒵₁.slice_commute 𝒵₁ b b z w).eq T
    rw [e, 𝒵₁.coefficientAtEmpty_slice]
  simp only [hs] at he
  change inner ℂ w ((𝒵₁.slice 𝒵₁ x x T).val C z) =
    inner ℂ w (((∑ i, 𝒵₁.slice 𝒵₁ (v i) (v i)) T).val C z)
  simpa only [sum_apply, Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply,
    inner_sum] using he

/-- A natural family commutes with each lifted multiplier. -/
theorem family_lift_natural
    (η : ∀ A, 𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₁.evolution.stateSpace A)
    (hη : ∀ A B (f : bordisms.Hom A B) x, η B (𝒵₁.evolution.op f x) = 𝒵₁.evolution.op f (η A x))
    {A B : Obj} {leftFamily₁ : bordisms.LeftFamily partitionFunction A B}
      (hT : InBicommutant partitionFunction identities.traceFolds leftFamily₁)
    (x : 𝒵₁.evolution.stateSpace A) :
    η B (𝒵₁.extended hT x) = 𝒵₁.extended hT (η A x) :=
  DFunLike.congr_fun (lift_natural_of_op_natural 𝒵₁.presentation 𝒵₁.presentation η identities.traceFolds
    (fun A B f => ContinuousLinearMap.ext (hη A B f)) hT) x

/-- A natural coefficient can be compressed to a projection in both variables. -/
theorem image_diagonal_coefficient
    (η : ∀ A, 𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₁.evolution.stateSpace A)
    (hη : ∀ A B (f : bordisms.Hom A B) x, η B (𝒵₁.evolution.op f x) = 𝒵₁.evolution.op f (η A x))
    {A : Obj} {leftFamily₂ : bordisms.LeftFamily partitionFunction A A}
      (hp : IsProjector partitionFunction identities.traceFolds leftFamily₂)
    (x : 𝒵₁.evolution.stateSpace A) :
    inner ℂ (𝒵₁.extended hp.mem x) (η A (𝒵₁.extended hp.mem x)) =
      inner ℂ (𝒵₁.extended hp.mem x) (η A x) := by
  rw [𝒵₁.family_lift_natural η hη hp.mem]
  rw [← ContinuousLinearMap.adjoint_inner_left]
  have hself : (𝒵₁.extended hp.mem).adjoint = 𝒵₁.extended hp.mem :=
    liftProjector_adjoint 𝒵₁.presentation (⟨A, leftFamily₂, hp⟩ : ProjectorImage bordisms partitionFunction
      identities.traceFolds)
  have hid : 𝒵₁.extended hp.mem (𝒵₁.extended hp.mem x) = 𝒵₁.extended hp.mem x :=
    lift_projector_fixed 𝒵₁.presentation hp x
  rw [hself, hid]

/-- Unitary isomorphisms of simple objects preserve coefficients of every natural family. -/
theorem unitary_image_coefficient
    (η : ∀ A, 𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₁.evolution.stateSpace A)
    (hη : ∀ A B (f : bordisms.Hom A B) x, η B (𝒵₁.evolution.op f x) = 𝒵₁.evolution.op f (η A x))
    {Y V : ProjectorImage bordisms partitionFunction identities.traceFolds} (e : Y ≅ V)
    (he : e.inv = imageDagger partitionFunction identities.traceFolds e.hom)
    (z : imageHilbert 𝒵₁.presentation V) :
    inner ℂ z.val (η V.obj z.val) =
      inner ℂ ((imageActionUnitary 𝒵₁.presentation e he).symm z).val
        (η Y.obj ((imageActionUnitary 𝒵₁.presentation e he).symm z).val) := by
  let v := (imageActionUnitary 𝒵₁.presentation e he).symm z
  have hv : supportedLift 𝒵₁.presentation e.inv z.val = v.val := by
    exact ((congrArg Subtype.val
      (imageActionUnitary_symm_apply 𝒵₁.presentation e he z)).trans
      (imageAction_apply 𝒵₁.presentation e.inv z)).symm
  have hz : supportedLift 𝒵₁.presentation e.hom v.val = z.val := by
    have h := congrArg Subtype.val ((imageActionUnitary 𝒵₁.presentation e he).apply_symm_apply z)
    exact (imageAction_apply 𝒵₁.presentation e.hom v).symm.trans h
  have hn := 𝒵₁.family_lift_natural η hη
    (show InBicommutant partitionFunction identities.traceFolds e.hom.val from e.hom.property.1) v.val
  change η V.obj (supportedLift 𝒵₁.presentation e.hom v.val) =
    supportedLift 𝒵₁.presentation e.hom (η Y.obj v.val) at hn
  calc
    _ = inner ℂ z.val (supportedLift 𝒵₁.presentation e.hom (η Y.obj v.val)) := by
      rw [← hn, hz]
    _ = inner ℂ ((supportedLift 𝒵₁.presentation e.hom).adjoint z.val) (η Y.obj v.val) :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = _ := by rw [← supportedLift_dagger, ← he, hv]

/-- One finite family of representative vectors expands the coefficient
of every natural family, without requiring a uniform bound on that family. -/
theorem finite_sector_coefficients (sectors : SectorRepresentatives bordisms partitionFunction
    identities.traceFolds)
    (A : Obj) (x : 𝒵₁.evolution.stateSpace A) (hx : 𝒵₁.FixedByHSProjector A x) :
    ∃ n : ℕ, ∃ i : Fin n → sectors.Index, ∃ v : ∀ l, 𝒵₁.sectorFiber sectors (i l),
      ∀ η : ∀ B, 𝒵₁.evolution.stateSpace B →L[ℂ] 𝒵₁.evolution.stateSpace B,
        (∀ B C (f : bordisms.Hom B C) y, η C (𝒵₁.evolution.op f y) = 𝒵₁.evolution.op f (η B y)) →
        inner ℂ x (η A x) = ∑ l, inner ℂ (v l).val (η (sectors.rep (i l)).obj (v l).val) := by
  classical
  obtain ⟨p, hp, ⟨a, ha⟩, hfix⟩ := hx
  obtain ⟨s, hs, _, hsum⟩ := finite_decomposition_of_regular partitionFunction identities.traceFolds hp ha
  let f : s → vNHom partitionFunction identities.traceFolds A A :=
    fun leftFamily₃ => ⟨leftFamily₃.val, (hs leftFamily₃.val leftFamily₃.property).1.1.mem⟩
  have hsumf : (∑ leftFamily₃ : s, f leftFamily₃) = ⟨p, hp.mem⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change (∑ leftFamily₃ : s, leftFamily₃.val) = p
    exact (Finset.sum_coe_sort s (fun leftFamily₃ : bordisms.LeftFamily partitionFunction A A =>
      leftFamily₃)).trans hsum
  let w : s → 𝒵₁.evolution.stateSpace A := fun leftFamily₃ => 𝒵₁.extended (hs leftFamily₃.val
    leftFamily₃.property).1.1.mem x
  have hwsum : ∑ leftFamily₃ : s, w leftFamily₃ = x := by
    have he := congrArg (liftLinear 𝒵₁.presentation identities.traceFolds A A) hsumf
    rw [map_sum] at he
    have hv := congrArg (fun T => T x) he
    change (∑ leftFamily₃ : s, 𝒵₁.extended (hs leftFamily₃.val leftFamily₃.property).1.1.mem) x =
      𝒵₁.extended hp.mem x at hv
    simpa only [sum_apply, hfix] using hv
  let Y (leftFamily₃ : s) : ProjectorImage bordisms partitionFunction identities.traceFolds :=
    ⟨A, leftFamily₃.val, (hs leftFamily₃.val leftFamily₃.property).1.1⟩
  let z (leftFamily₃ : s) : imageHilbert 𝒵₁.presentation (Y leftFamily₃) :=
    ⟨w leftFamily₃, (mem_projSpace _ _).mpr
      (lift_projector_fixed 𝒵₁.presentation (hs leftFamily₃.val leftFamily₃.property).1.1 x)⟩
  have hcover (leftFamily₃ : s) := sectors.covers (Y leftFamily₃) (hs leftFamily₃.val leftFamily₃.property).1
  choose i e he using hcover
  let v (leftFamily₃ : s) : 𝒵₁.sectorFiber sectors (i leftFamily₃) :=
    (imageActionUnitary 𝒵₁.presentation (e leftFamily₃) (he leftFamily₃)).symm (z leftFamily₃)
  have hcoef (η : ∀ B, 𝒵₁.evolution.stateSpace B →L[ℂ] 𝒵₁.evolution.stateSpace B)
      (hη : ∀ B C (f : bordisms.Hom B C) y, η C (𝒵₁.evolution.op f y) = 𝒵₁.evolution.op f (η B y)) :
      inner ℂ x (η A x) = ∑ leftFamily₃ : s, inner ℂ (v leftFamily₃).val (η (sectors.rep (i leftFamily₃)).obj
        (v leftFamily₃).val) := by
    calc
      _ = ∑ leftFamily₃ : s, inner ℂ (w leftFamily₃) (η A x) := by
        nth_rw 1 [← hwsum]
        rw [sum_inner]
      _ = ∑ leftFamily₃ : s, inner ℂ (w leftFamily₃) (η A (w leftFamily₃)) := by
        apply Finset.sum_congr rfl
        intro leftFamily₃ _
        exact (𝒵₁.image_diagonal_coefficient η hη (hs leftFamily₃.val leftFamily₃.property).1.1 x).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro leftFamily₃ _
        exact 𝒵₁.unitary_image_coefficient η hη (e leftFamily₃) (he leftFamily₃) (z leftFamily₃)
  let E := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, fun l => i (E l), fun l => v (E l), fun η hη => ?_⟩
  exact (hcoef η hη).trans (E.sum_comp
    (fun leftFamily₃ : s => inner ℂ (v leftFamily₃).val (η (sectors.rep (i leftFamily₃)).obj
      (v leftFamily₃).val))).symm

/-- Conjugate a family of linear operators by the canonical antiunitaries. -/
def conjugateFamily (η : ∀ A, 𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₁.evolution.stateSpace A) (A : Obj) :
    𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₁.evolution.stateSpace A :=
  (𝒵₁.𝒯 A).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((η (kets.bar A)).comp (𝒵₁.𝒯 A).toContinuousLinearEquiv.toContinuousLinearMap)

theorem conjugateFamily_apply (η : ∀ A, 𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₁.evolution.stateSpace A)
    (A : Obj) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.conjugateFamily η A x =
      (𝒵₁.𝒯 A).symm (η (kets.bar A) (𝒵₁.𝒯 A x)) := rfl

/-- Naturality of 𝒯̂ for all bordisms implies naturality of the conjugated family. -/
theorem conjugateFamily_natural (η : ∀ A, 𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₁.evolution.stateSpace A)
    (hη : ∀ A B (f : bordisms.Hom A B) x, η B (𝒵₁.evolution.op f x) = 𝒵₁.evolution.op f (η A x))
    (A B : Obj) (f : bordisms.Hom A B) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.conjugateFamily η B (𝒵₁.evolution.op f x) = 𝒵₁.evolution.op f (𝒵₁.conjugateFamily η A x) := by
  apply (𝒵₁.𝒯 B).injective
  rw [𝒵₁.conjugateFamily_apply, 𝒵₁.conjugateFamily_apply, LinearIsometryEquiv.apply_symm_apply,
    ← 𝒵₁.𝒯_natural f x, hη, ← 𝒵₁.𝒯_natural, LinearIsometryEquiv.apply_symm_apply]

/-- The conjugated family computes the complex conjugate diagonal coefficient. -/
theorem conjugate_diagonal_coefficient (η : ∀ A, 𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₁.evolution.stateSpace A)
    (A : Obj) (x : 𝒵₁.evolution.stateSpace A) :
    inner ℂ (𝒵₁.𝒯 A x) (η (kets.bar A) (𝒵₁.𝒯 A x)) =
      star (inner ℂ x (𝒵₁.conjugateFamily η A x)) := by
  have h := kets.inner_antiunitary 𝒵₁.evolution 𝒵₁.gradedTensor.toFactorization 𝒵₁.snake A x
    (𝒵₁.conjugateFamily η A x)
  change inner ℂ (𝒵₁.𝒯 A x)
    (𝒵₁.𝒯 A ((𝒵₁.𝒯 A).symm (η (kets.bar A) (𝒵₁.𝒯 A x)))) =
      inner ℂ (𝒵₁.conjugateFamily η A x) x at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.trans (by simpa only [starRingEnd_apply] using
    (inner_conj_symm (𝒵₁.conjugateFamily η A x) x).symm)

/-- Simultaneous finite representative-sector expansions of a diagonal
slice and its conjugate diagonal slice, using the same representative vectors. -/
theorem slice_sector_expansion (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)
    (A : Obj) (x : 𝒵₁.evolution.stateSpace A) (hx : 𝒵₁.FixedByHSProjector A x) :
    ∃ n : ℕ, ∃ i : Fin n → sectors.Index, ∃ v : ∀ l, 𝒵₁.sectorFiber sectors (i l),
      𝒵₁.slice 𝒵₁ x x = ∑ l, 𝒵₁.slice 𝒵₁ (v l).val (v l).val ∧
      𝒵₁.slice 𝒵₁ (𝒵₁.𝒯 A x) (𝒵₁.𝒯 A x) =
        ∑ l, 𝒵₁.slice 𝒵₁ (𝒵₁.𝒯 _ (v l).val) (𝒵₁.𝒯 _ (v l).val) := by
  obtain ⟨n, i, v, hc⟩ := 𝒵₁.finite_sector_coefficients sectors A x hx
  refine ⟨n, i, v, ?_, ?_⟩
  · exact 𝒵₁.slice_eq_sum_of_coefficients x (fun l => (sectors.rep (i l)).obj) (fun l => (v l).val)
      (fun T => hc (fun B => T.val B) T.property)
  · apply 𝒵₁.slice_eq_sum_of_coefficients (𝒵₁.𝒯 A x)
      (fun l => kets.bar (sectors.rep (i l)).obj) (fun l => 𝒵₁.𝒯 _ (v l).val)
    intro T
    simp only [𝒵₁.conjugate_diagonal_coefficient]
    rw [hc (𝒵₁.conjugateFamily (fun B => T.val B))
      (𝒵₁.conjugateFamily_natural (fun B => T.val B) T.property)]
    exact map_sum (starAddEquiv : ℂ ≃+ ℂ) _ _

end Wormholes.TracePairingData.Realization
