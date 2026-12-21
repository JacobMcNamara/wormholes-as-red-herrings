module

public import Wormholes.TensoratorCoefficients

/-!
# The bilinear maps tested by (9.12)

Use f† to obtain a map 𝒵(μ) ⊗ 𝒵(ν) → 𝒵(ρ). Its matrix
coefficients are the scalars in `tensoratorCoefficient`. We show
that g intertwines this map exactly when it preserves those scalars,
and that it suffices to check this in orthonormal bases.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.Realization

open EuclideanEvolution

universe h h'

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
    (𝒵₂ : Realization.{h'} identities partitionFunction)
  (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)

/-- The bilinear map (x,y) ↦ 𝒵(f†) φ^𝒵(x ⊗ y). -/
def fusionMap (c : identities.TensoratorTest sectors) :
    𝒵₁.sectorFiber sectors c.μ →L[ℂ] 𝒵₁.sectorFiber sectors c.ν →L[ℂ] 𝒵₁.sectorFiber sectors c.ρ :=
  let A := (sectors.rep c.μ).obj
  let B := (sectors.rep c.ν).obj
  let p : 𝒵₁.sectorFiber sectors c.μ →L[ℂ] 𝒵₁.sectorFiber sectors c.ν →L[ℂ] 𝒵₁.evolution.stateSpace
    (disjointUnion.obj A B) :=
    (𝒵₁.gradedTensor.pure A B).bilinearComp
      (projInclusion (liftProjector 𝒵₁.presentation (sectors.rep c.μ)))
      (projInclusion (liftProjector 𝒵₁.presentation (sectors.rep c.ν)))
  let e := (imageOfIdentityUnitary identities.traceFolds 𝒵₁.presentation (disjointUnion.obj A B)).symm
  let t : 𝒵₁.evolution.stateSpace (disjointUnion.obj A B) →L[ℂ] 𝒵₁.sectorFiber sectors c.ρ :=
    (imageAction 𝒵₁.presentation (imageDagger partitionFunction identities.traceFolds c.testMorphism)).comp
      e.toContinuousLinearEquiv.toContinuousLinearMap
  (t.postcomp (𝒵₁.sectorFiber sectors c.ν)).comp p

theorem fusionMap_apply (c : identities.TensoratorTest sectors) (x : 𝒵₁.sectorFiber sectors c.μ)
    (y : 𝒵₁.sectorFiber sectors c.ν) :
    𝒵₁.fusionMap sectors c x y =
      imageAction 𝒵₁.presentation (imageDagger partitionFunction identities.traceFolds c.testMorphism)
        ((imageOfIdentityUnitary identities.traceFolds 𝒵₁.presentation _).symm (𝒵₁.gradedTensor.pure _ _
          x.val y.val)) := rfl

/-- The order of the arguments here uses the conjugate-linear first
argument convention for the complex inner product. -/
theorem tensoratorCoefficient_eq_inner_fusionMap (c : identities.TensoratorTest sectors)
    (x : 𝒵₁.sectorFiber sectors c.μ) (y : 𝒵₁.sectorFiber sectors c.ν) (z : 𝒵₁.sectorFiber sectors c.ρ) :
    𝒵₁.tensoratorCoefficient sectors c x y z = inner ℂ (𝒵₁.fusionMap sectors c x y) z := by
  rw [𝒵₁.fusionMap_apply, imageAction_dagger, ContinuousLinearMap.adjoint_inner_left,
    LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
  rfl

theorem intertwinesTensoratorAt_iff_fusionMap (g : 𝒵₁.SectorUnitaries 𝒵₂ sectors)
    (c : identities.TensoratorTest sectors) :
    𝒵₁.intertwinesTensoratorAt 𝒵₂ sectors g c ↔
      ∀ x y, g c.ρ (𝒵₁.fusionMap sectors c x y) = 𝒵₂.fusionMap sectors c (g c.μ x) (g c.ν y) := by
  constructor
  · intro h x y
    apply ext_inner_right ℂ
    intro w
    obtain ⟨z, rfl⟩ := (g c.ρ).surjective w
    rw [LinearIsometryEquiv.inner_map_map, ← 𝒵₁.tensoratorCoefficient_eq_inner_fusionMap,
      ← 𝒵₂.tensoratorCoefficient_eq_inner_fusionMap]
    exact h x y z
  · intro h x y z
    rw [𝒵₁.tensoratorCoefficient_eq_inner_fusionMap, 𝒵₂.tensoratorCoefficient_eq_inner_fusionMap,
      ← h x y, LinearIsometryEquiv.inner_map_map]

private theorem bilinear_basis_iff {A B C I J : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    (a : Module.Basis I ℂ A) (b : Module.Basis J ℂ B)
    (L T : A →L[ℂ] B →L[ℂ] C) :
    (∀ x y, L x y = T x y) ↔ ∀ i j, L (a i) (b j) = T (a i) (b j) := by
  refine ⟨fun h i j => h (a i) (b j), ?_⟩
  intro h x y
  have e : L.toLinearMap = T.toLinearMap := by
    apply a.ext
    intro i
    have ei : (L (a i)).toLinearMap = (T (a i)).toLinearMap := b.ext (h i)
    exact ContinuousLinearMap.ext (fun v => LinearMap.congr_fun ei v)
  exact DFunLike.congr_fun (DFunLike.congr_fun e x) y

/-- A fixed orthonormal basis for each finite-dimensional sector. -/
def sectorBasis (i : sectors.Index) :
    OrthonormalBasis (Fin (Module.finrank ℂ (𝒵₁.sectorFiber sectors i))) ℂ (𝒵₁.sectorFiber sectors i) :=
  letI := 𝒵₁.sector_finite sectors i
  stdOrthonormalBasis ℂ (𝒵₁.sectorFiber sectors i)

/-- For fixed μ,ν,ρ and f, test (9.12) on the two orthonormal bases of inputs. -/
theorem intertwinesTensoratorAt_iff_basis (g : 𝒵₁.SectorUnitaries 𝒵₂ sectors)
    (c : identities.TensoratorTest sectors) :
    𝒵₁.intertwinesTensoratorAt 𝒵₂ sectors g c ↔ ∀ a b,
      g c.ρ (𝒵₁.fusionMap sectors c (𝒵₁.sectorBasis sectors c.μ a) (𝒵₁.sectorBasis sectors c.ν b)) =
      𝒵₂.fusionMap sectors c (g c.μ (𝒵₁.sectorBasis sectors c.μ a)) (g c.ν (𝒵₁.sectorBasis sectors c.ν b)) := by
  rw [𝒵₁.intertwinesTensoratorAt_iff_fusionMap]
  let L : 𝒵₁.sectorFiber sectors c.μ →L[ℂ] 𝒵₁.sectorFiber sectors c.ν →L[ℂ] 𝒵₂.sectorFiber sectors c.ρ :=
    ((g c.ρ).toContinuousLinearEquiv.toContinuousLinearMap.postcomp (𝒵₁.sectorFiber sectors c.ν)).comp
      (𝒵₁.fusionMap sectors c)
  let T : 𝒵₁.sectorFiber sectors c.μ →L[ℂ] 𝒵₁.sectorFiber sectors c.ν →L[ℂ] 𝒵₂.sectorFiber sectors c.ρ :=
    (𝒵₂.fusionMap sectors c).bilinearComp
      (g c.μ).toContinuousLinearEquiv.toContinuousLinearMap
      (g c.ν).toContinuousLinearEquiv.toContinuousLinearMap
  exact bilinear_basis_iff (𝒵₁.sectorBasis sectors c.μ).toBasis (𝒵₁.sectorBasis sectors c.ν).toBasis L T

/-- Equivalently, test the original scalar coefficients on a finite set of
triples, using the image of the third basis to separate output vectors. -/
theorem intertwinesTensoratorAt_iff_basis_scalar (g : 𝒵₁.SectorUnitaries 𝒵₂ sectors)
    (c : identities.TensoratorTest sectors) :
    𝒵₁.intertwinesTensoratorAt 𝒵₂ sectors g c ↔ ∀ a b d,
      𝒵₁.tensoratorCoefficient sectors c (𝒵₁.sectorBasis sectors c.μ a) (𝒵₁.sectorBasis sectors c.ν b)
        (𝒵₁.sectorBasis sectors c.ρ d) =
      𝒵₂.tensoratorCoefficient sectors c (g c.μ (𝒵₁.sectorBasis sectors c.μ a))
        (g c.ν (𝒵₁.sectorBasis sectors c.ν b))
        (g c.ρ (𝒵₁.sectorBasis sectors c.ρ d)) := by
  refine ⟨fun h a b d => h _ _ _, ?_⟩
  intro h
  apply (𝒵₁.intertwinesTensoratorAt_iff_basis 𝒵₂ sectors g c).mpr
  intro a b
  apply InnerProductSpace.ext_inner_right_basis
    ((𝒵₁.sectorBasis sectors c.ρ).toBasis.map (g c.ρ).toLinearEquiv)
  intro d
  have hc := h a b d
  rw [𝒵₁.tensoratorCoefficient_eq_inner_fusionMap, 𝒵₂.tensoratorCoefficient_eq_inner_fusionMap] at hc
  exact ((g c.ρ).inner_map_map _ (𝒵₁.sectorBasis sectors c.ρ d)).trans hc

end Wormholes.TracePairingData.Realization
