module
public import Wormholes.RecoverSectorUnitaries
public import Wormholes.ParityRecovery

/-!
# Matrix coefficients of the tensorator equation (9.12)

Let μ, ν, ρ be represented by images of minimal projectors on
A, B, C. For f ∶ ρ → A ⊔ B, take the inner product of the tensor
product of x ∈ 𝒵(μ) and y ∈ 𝒵(ν) with 𝒵(f)z, z ∈ 𝒵(ρ).
Only the component of f in μ ⊔ ν contributes. As f and z vary,
the vectors 𝒵(f)z span a dense subspace of ℋ̃_{A ⊔ B}.

The resulting scalar depends on vectors. The fusion coefficient
N_{μν}^ρ in §8.2 is the dimension of 𝒱_{μν}^ρ in (8.11).
-/
@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData
universe h h'
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

/-- A test of (9.12) consists of μ,ν,ρ and an arbitrary f : ρ → A ⊔ B.
A and B carry the minimal projectors representing μ and ν. Here f need
not factor through μ ⊔ ν. In (9.11) a component of the tensorator
itself is a morphism ρ → μ ⊔ ν. -/
structure AnalyticData.TensoratorTest (identities : AnalyticData kets) (sectors :
    SectorRepresentatives bordisms partitionFunction identities.traceFolds) where
  μ : sectors.Index
  ν : sectors.Index
  ρ : sectors.Index
  testMorphism : sectors.rep ρ ⟶ identityProjector partitionFunction identities.traceFolds (disjointUnion.obj
    (sectors.rep μ).obj (sectors.rep ν).obj)

namespace Realization

open EuclideanEvolution
variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
  (𝒵₂ : Realization.{h'} identities partitionFunction)
  (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)

/-- The scalar ⟨φ^𝒵(x ⊗ y) | 𝒵(f)z⟩. The first variable is conjugate-linear. -/
def tensoratorCoefficient (c : identities.TensoratorTest sectors)
    (x : 𝒵₁.sectorFiber sectors c.μ) (y : 𝒵₁.sectorFiber sectors c.ν) (z : 𝒵₁.sectorFiber sectors c.ρ) : ℂ :=
  inner ℂ (𝒵₁.gradedTensor.pure _ _ x.val y.val)
    (imageVector 𝒵₁.presentation sectors.rep _ ⟨c.ρ, c.testMorphism, z⟩)

/-- The component of (9.12) tested against 𝒵(f)z for all x, y and z. -/
def intertwinesTensoratorAt (g : 𝒵₁.SectorUnitaries 𝒵₂ sectors) (c : identities.TensoratorTest sectors) : Prop :=
  ∀ x y z, 𝒵₁.tensoratorCoefficient sectors c x y z =
    𝒵₂.tensoratorCoefficient sectors c (g c.μ x) (g c.ν y) (g c.ρ z)

theorem tensoratorCoefficient_transport (u : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution)
    (c : identities.TensoratorTest sectors)
    (x : 𝒵₁.sectorFiber sectors c.μ) (y : 𝒵₁.sectorFiber sectors c.ν) (z : 𝒵₁.sectorFiber sectors c.ρ) :
    𝒵₂.tensoratorCoefficient sectors c (𝒵₁.sectorUnitariesOf 𝒵₂ sectors u c.μ x)
      (𝒵₁.sectorUnitariesOf 𝒵₂ sectors u c.ν y)
      (𝒵₁.sectorUnitariesOf 𝒵₂ sectors u c.ρ z) =
    inner ℂ (𝒵₂.gradedTensor.pure _ _ (u.app _ x.val) (u.app _ y.val))
      (u.app _ (imageVector 𝒵₁.presentation sectors.rep _ ⟨c.ρ, c.testMorphism, z⟩)) := by
  rw [u.imageVector_eq 𝒵₁.presentation 𝒵₂.presentation]
  rfl

theorem closed_tensoratorCoefficient (v : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution)
    (c : identities.TensoratorTest sectors) :
    IsClosed {g | 𝒵₁.intertwinesTensoratorAt 𝒵₂ sectors (𝒵₁.sectorUnitariesOf 𝒵₂ sectors (v.translate g))
      c} := by
  simp only [intertwinesTensoratorAt, Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  apply isClosed_iInter
  intro z
  simp only [𝒵₁.tensoratorCoefficient_transport]
  apply isClosed_eq continuous_const
  exact (𝒵₂.gradedTensor.pure _ _).continuous₂.comp
    ((v.continuous_translate _ x.val).prodMk (v.continuous_translate _ y.val))
      |>.inner (v.continuous_translate _ _)

theorem intertwinesTensoratorAt_of_tensor (u : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution)
    (ht : ∀ A B x y, u.app (disjointUnion.obj A B) (𝒵₁.gradedTensor.pure A B x y) =
      𝒵₂.gradedTensor.pure A B (u.app A x) (u.app B y))
    (c : identities.TensoratorTest sectors) :
    𝒵₁.intertwinesTensoratorAt 𝒵₂ sectors (𝒵₁.sectorUnitariesOf 𝒵₂ sectors u) c := by
  intro x y z
  rw [𝒵₁.tensoratorCoefficient_transport, ← ht, LinearIsometryEquiv.inner_map_map]
  rfl

theorem tensor_sectors_of_coefficients (u : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution)
    (h : ∀ c : identities.TensoratorTest sectors, 𝒵₁.intertwinesTensoratorAt 𝒵₂ sectors (𝒵₁.sectorUnitariesOf
      𝒵₂ sectors u) c)
    (i j : sectors.Index) (x : 𝒵₁.sectorFiber sectors i) (y : 𝒵₁.sectorFiber sectors j) :
    u.app (disjointUnion.obj (sectors.rep i).obj (sectors.rep j).obj) (𝒵₁.gradedTensor.pure _ _ x.val y.val) =
      𝒵₂.gradedTensor.pure _ _ (u.app _ x.val) (u.app _ y.val) := by
  let A := disjointUnion.obj (sectors.rep i).obj (sectors.rep j).obj
  let a := 𝒵₁.gradedTensor.pure _ _ x.val y.val
  let b := 𝒵₂.gradedTensor.pure _ _ (u.app _ x.val) (u.app _ y.val)
  have he : innerSL ℂ a =
      (innerSL ℂ b).comp (u.app A).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (imageVector_dense 𝒵₁.presentation sectors A))
    rintro _ ⟨⟨k, f, z⟩, rfl⟩
    exact (h ⟨i, j, k, f⟩ x y z).trans
      (𝒵₁.tensoratorCoefficient_transport 𝒵₂ sectors u ⟨i, j, k, f⟩ x y z)
  apply ext_inner_right ℂ
  intro w
  obtain ⟨v, rfl⟩ := (u.app A).surjective w
  rw [LinearIsometryEquiv.inner_map_map]
  exact DFunLike.congr_fun he v

theorem directSumUnitary_sector (g : 𝒵₁.SectorUnitaries 𝒵₂ sectors) (i : sectors.Index)
    (x : 𝒵₁.sectorFiber sectors i) :
    𝒵₁.inducedUnitary 𝒵₂ sectors g (sectors.rep i).obj x.val = (g i x).val := by
  let f := imageι partitionFunction identities.traceFolds (sectors.rep i)
  have h := directSumUnitary_imageVector 𝒵₁.presentation 𝒵₂.presentation sectors g (sectors.rep i).obj ⟨i,f,x⟩
  change 𝒵₁.inducedUnitary 𝒵₂ sectors g (sectors.rep i).obj
    (imageOfIdentityUnitary identities.traceFolds 𝒵₁.presentation _ (imageAction 𝒵₁.presentation f x)) =
    imageOfIdentityUnitary identities.traceFolds 𝒵₂.presentation _ (imageAction 𝒵₂.presentation f (g i x)) at h
  rw [show f = imageι partitionFunction identities.traceFolds (sectors.rep i) from rfl,
    imageOfIdentityUnitary_ι, imageOfIdentityUnitary_ι] at h
  exact h

theorem sectorUnitariesOf_unitaryIntertwinerOfSectors (g : 𝒵₁.SectorUnitaries 𝒵₂ sectors)
    (hv : 𝒵₁.inducedUnitary 𝒵₂ sectors g spatial.empty 𝒵₁.evolution.one = 𝒵₂.evolution.one) :
    𝒵₁.sectorUnitariesOf 𝒵₂ sectors (𝒵₁.unitaryIntertwinerOfSectors 𝒵₂ sectors g hv) = g := by
  funext i
  apply LinearIsometryEquiv.ext
  intro x
  exact Subtype.ext (𝒵₁.directSumUnitary_sector 𝒵₂ sectors g i x)

end Realization
end Wormholes.TracePairingData
