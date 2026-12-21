module

public import Wormholes.SliceDetection
public import Wormholes.TensorSumInPreparedSubspace

/-!
# Schur orthogonality on 𝒵(μ) and 𝒵(ν)

Evaluate the two matrix coefficients of the orthogonal projector
onto the closed span of manifold states at ∅ (`momentAtUnit`).
For distinct simple objects μ,ν the result is zero. For x,y ∈ 𝒵(μ)
it is |⟨x,y⟩|² / d_μ. Here d_μ = dim ℂ 𝒵(μ) by `sectorFiber_finrank`.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace Realization

variable {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction)

open EuclideanEvolution

/-- Compress a bordism to the images of two projections. -/
def compressedBordism (Y V : ProjectorImage bordisms partitionFunction identities.traceFolds)
    (f : bordisms.Hom Y.obj V.obj) :
    Y ⟶ V :=
  ⟨fun A => (V.projector A).comp
      ((regularL partitionFunction identities.traceFolds (bordisms.ket partitionFunction f) A).comp
        (Y.projector A)),
    inBicommutant_comp partitionFunction identities.traceFolds
      (inBicommutant_comp partitionFunction identities.traceFolds Y.isProjector.mem (regularL_inBicommutant
        partitionFunction identities.traceFolds _))
      V.isProjector.mem,
    fun A x => V.isProjector.idem A _,
    fun A x => by
      change V.projector A (regularL partitionFunction identities.traceFolds (bordisms.ket partitionFunction f) A
        (Y.projector A (Y.projector A x))) = _
      rw [Y.isProjector.idem]
      rfl⟩

theorem supportedLift_compressedBordism (Y V : ProjectorImage bordisms partitionFunction identities.traceFolds)
    (f : bordisms.Hom Y.obj V.obj) :
    supportedLift 𝒵.presentation (compressedBordism (identities := identities) Y V f) =
      (liftProjector 𝒵.presentation V).comp
        ((𝒵.evolution.op f).comp (liftProjector 𝒵.presentation Y)) := by
  change lift 𝒵.presentation
    (inBicommutant_comp partitionFunction identities.traceFolds
      (inBicommutant_comp partitionFunction identities.traceFolds Y.isProjector.mem (regularL_inBicommutant
        partitionFunction identities.traceFolds _))
      V.isProjector.mem) = _
  rw [lift_comp 𝒵.presentation
    (inBicommutant_comp partitionFunction identities.traceFolds Y.isProjector.mem (regularL_inBicommutant
      partitionFunction identities.traceFolds _))
    V.isProjector.mem,
    lift_comp 𝒵.presentation Y.isProjector.mem (regularL_inBicommutant partitionFunction identities.traceFolds
      _),
    lift_bordism]
  rfl

theorem inner_compressedBordism (Y V : ProjectorImage bordisms partitionFunction identities.traceFolds)
    (f : bordisms.Hom Y.obj V.obj) (x : imageHilbert 𝒵.presentation Y)
    (y : imageHilbert 𝒵.presentation V) :
    inner ℂ y.val (𝒵.evolution.op f x.val) =
      inner ℂ y.val (supportedLift 𝒵.presentation (compressedBordism (identities :=
        identities) Y V f) x.val) := by
  rw [𝒵.supportedLift_compressedBordism, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, projSpace_fixed,
    ← (liftProjector 𝒵.presentation V).adjoint_inner_left,
    liftProjector_adjoint, projSpace_fixed]

/-- Pairing y ⊗ 𝒯̂_A x with the state prepared by |N⟩_Bord gives ⟨y|N̂ x⟩. -/
theorem inner_pure_prepare {A B : Obj} (x : 𝒵.evolution.stateSpace A) (y : 𝒵.evolution.stateSpace B)
    (a : reflection.Filling (disjointUnion.obj B (kets.bar A))) :
    inner ℂ (𝒵.gradedTensor.pure B (kets.bar A) y (𝒵.𝒯 A x))
      (𝒵.evolution.prepare (disjointUnion.obj B (kets.bar A)) a) =
      inner ℂ y (𝒵.evolution.op ((kets.ketBordism A B).symm ((spatial.prepare _).symm a)) x) := by
  have hc := (𝒵.presentation A B).matrix_coeff
    ((kets.ketBordism A B).symm ((spatial.prepare _).symm a)) x y
  change inner ℂ y (𝒵.evolution.op ((kets.ketBordism A B).symm ((spatial.prepare _).symm a)) x) =
    inner ℂ (𝒵.gradedTensor.pure B (kets.bar A) y (𝒵.𝒯 A x))
      (𝒵.evolution.op (kets.ketBordism A B ((kets.ketBordism A B).symm ((spatial.prepare _).symm a)))
        𝒵.evolution.one) at hc
  simpa only [Equiv.apply_symm_apply, EuclideanEvolution.prepare] using hc.symm

variable (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)

theorem sector_bordism_coefficient_zero (i j : sectors.Index) (hij : i ≠ j)
    (f : bordisms.Hom (sectors.rep i).obj (sectors.rep j).obj)
    (x : 𝒵.sectorFiber sectors i) (y : 𝒵.sectorFiber sectors j) : inner ℂ y.val (𝒵.evolution.op f x.val) =
      0 := by
  rw [𝒵.inner_compressedBordism]
  have hz := sectors.separate i j hij (compressedBordism (identities := identities) (sectors.rep i)
    (sectors.rep j) f)
  rw [hz]
  have hzero : supportedLift 𝒵.presentation (0 : sectors.rep i ⟶ sectors.rep j) = 0 :=
    (liftLinear 𝒵.presentation identities.traceFolds (sectors.rep i).obj (sectors.rep j).obj).map_zero
  rw [hzero, zero_apply, inner_zero_right]

theorem sector_bordism_scalar (i : sectors.Index) (f : bordisms.Hom (sectors.rep i).obj (sectors.rep i).obj) :
    ∃ c : ℂ, ∀ x y : 𝒵.sectorFiber sectors i, inner ℂ y.val (𝒵.evolution.op f x.val) = c * inner ℂ y x := by
  obtain ⟨c, hc⟩ := ProjectorImage.scalar_end cylinders (sectors.minimal i)
    (compressedBordism (identities := identities) (sectors.rep i) (sectors.rep i) f)
  refine ⟨c, fun x y => ?_⟩
  rw [𝒵.inner_compressedBordism, hc, supportedLift_smul]
  change inner ℂ y.val (c • liftProjector 𝒵.presentation (sectors.rep i) x.val) = _
  rw [projSpace_fixed, inner_smul_right]
  rfl

/-- The mixed moment at ∅ vanishes for distinct μ-sectors. -/
theorem momentAtUnit_sectors_ne (i j : sectors.Index) (hij : i ≠ j)
    (x : 𝒵.sectorFiber sectors i) (y : 𝒵.sectorFiber sectors j) :
    𝒵.momentAtUnit
      (𝒵.slice 𝒵 (𝒵.𝒯 _ x.val) (𝒵.𝒯 _ x.val) * 𝒵.slice 𝒵 y.val y.val) = 0 := by
  rw [← 𝒵.slice_tensor, 𝒵.momentAtUnit_slice]
  have hz : 𝒵.preparedProjector.val _
      (𝒵.gradedTensor.pure _ _ y.val (𝒵.𝒯 _ x.val)) = 0 := by
    apply (𝒵.preparedProjector_eq_zero_iff _ _).mpr
    intro a
    apply inner_eq_zero_symm.mpr
    rw [𝒵.inner_pure_prepare]
    exact 𝒵.sector_bordism_coefficient_zero sectors i j hij _ x y
  rw [hz, inner_zero_right]

theorem sector_nontrivial (i : sectors.Index) : Nontrivial (𝒵.sectorFiber sectors i) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro hs
  let := hs
  have he : (𝟙 (sectors.rep i)) = (0 : sectors.rep i ⟶ sectors.rep i) := by
    apply imageAction_injective 𝒵.presentation
    exact Subsingleton.elim _ _
  exact (sectors.minimal i).2.1 (congrArg (fun f : sectors.rep i ⟶ sectors.rep i => f.val) he)

/-- On one representative sector, the moment is the squared matrix
coefficient divided by the complex dimension of that sector. -/
theorem momentAtUnit_sectors_eq (i : sectors.Index) (x y : 𝒵.sectorFiber sectors i) :
    𝒵.momentAtUnit
      (𝒵.slice 𝒵 (𝒵.𝒯 _ x.val) (𝒵.𝒯 _ x.val) * 𝒵.slice 𝒵 y.val y.val) =
      ((‖inner ℂ x y‖ ^ 2 : ℝ) : ℂ) / (Module.finrank ℂ (𝒵.sectorFiber sectors i) : ℂ) := by
  classical
  let := 𝒵.sector_finite sectors i
  let := 𝒵.sector_nontrivial sectors i
  let d := Module.finrank ℂ (𝒵.sectorFiber sectors i)
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Module.finrank_pos)
  let e := stdOrthonormalBasis ℂ (𝒵.sectorFiber sectors i)
  let tensorSum := ∑ k, 𝒵.gradedTensor.pure (sectors.rep i).obj (kets.bar (sectors.rep i).obj)
    (e k).val (𝒵.𝒯 _ (e k).val)
  let v := 𝒵.gradedTensor.pure (sectors.rep i).obj (kets.bar (sectors.rep i).obj) y.val (𝒵.𝒯 _ x.val)
  let α : ℂ := inner ℂ x y / (d : ℂ)
  obtain ⟨a, ha⟩ := minimal_is_hilbertSchmidt partitionFunction identities.traceFolds cylinders
    (sectors.minimal i)
  have hsum : tensorSum ∈ preparedSubspace (𝒵.evolution.prepare (disjointUnion.obj (sectors.rep i).obj
    (kets.bar (sectors.rep i).obj))) :=
    𝒵.tensorSum_mem_of_hsProjector (sectors.rep i) ha e
  have hvsum : inner ℂ v tensorSum = inner ℂ y x := by
    change inner ℂ (𝒵.gradedTensor.pure _ _ y.val (𝒵.𝒯 _ x.val))
      (∑ k, 𝒵.gradedTensor.pure _ _ (e k).val (𝒵.𝒯 _ (e k).val)) = _
    rw [𝒵.inner_tensorSum, ← 𝒵.liftProjector_eq_sum, projSpace_fixed]
    rfl
  have hzero : 𝒵.preparedProjector.val _ (v - α • tensorSum) = 0 := by
    apply (𝒵.preparedProjector_eq_zero_iff _ _).mpr
    intro b
    apply inner_eq_zero_symm.mpr
    let f := (kets.ketBordism (sectors.rep i).obj (sectors.rep i).obj).symm ((spatial.prepare _).symm b)
    obtain ⟨c, hc⟩ := 𝒵.sector_bordism_scalar sectors i f
    have hcoeff : inner ℂ v (𝒵.evolution.prepare _ b) = c * inner ℂ y x := by
      rw [𝒵.inner_pure_prepare]
      exact hc x y
    have hsumcoeff : inner ℂ tensorSum (𝒵.evolution.prepare _ b) = c * (d : ℂ) := by
      change inner ℂ (∑ k, 𝒵.gradedTensor.pure _ _ (e k).val (𝒵.𝒯 _ (e k).val))
        (𝒵.evolution.prepare _ b) = _
      rw [sum_inner]
      have he (k) : inner ℂ (𝒵.gradedTensor.pure _ _ (e k).val (𝒵.𝒯 _ (e k).val))
          (𝒵.evolution.prepare _ b) = c := by
        rw [𝒵.inner_pure_prepare, hc]
        simp
      simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_comm _ _
    rw [inner_sub_left, inner_smul_left, hcoeff, hsumcoeff]
    simp only [α, map_div₀, map_natCast, inner_conj_symm]
    field_simp
    ring
  have hproj : 𝒵.preparedProjector.val _ v = α • tensorSum := by
    rw [map_sub, map_smul, 𝒵.preparedProjector_fixed _ tensorSum hsum, sub_eq_zero] at hzero
    exact hzero
  rw [← 𝒵.slice_tensor, 𝒵.momentAtUnit_slice]
  change inner ℂ v (𝒵.preparedProjector.val _ v) = _
  rw [hproj, inner_smul_right, hvsum]
  change (inner ℂ x y / (d : ℂ)) * inner ℂ y x = _
  rw [← inner_conj_symm y x]
  rw [div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Schur orthogonality for the moments at ∅. -/
theorem momentAtUnit_sectors (i j : sectors.Index) (x : 𝒵.sectorFiber sectors i) (y : 𝒵.sectorFiber sectors j) :
    𝒵.momentAtUnit
      (𝒵.slice 𝒵 (𝒵.𝒯 _ x.val) (𝒵.𝒯 _ x.val) * 𝒵.slice 𝒵 y.val y.val) =
      if h : i = j then ((‖inner ℂ (h ▸ x : 𝒵.sectorFiber sectors j) y‖ ^ 2 : ℝ) : ℂ) /
        (Module.finrank ℂ (𝒵.sectorFiber sectors j) : ℂ) else 0 := by
  classical
  by_cases h : i = j
  · subst j
    simpa using 𝒵.momentAtUnit_sectors_eq sectors i x y
  · rw [dite_eq_right h]
    exact 𝒵.momentAtUnit_sectors_ne sectors i j h x y

end Realization
end Wormholes.TracePairingData
