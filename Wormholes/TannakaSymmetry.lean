module

public import Wormholes.TannakaParity
public import Wormholes.TannakaDiagonal

/-!
# Unitary monoidal symmetries of the completed fiber functor

A symmetry on the completion acts on every object and intertwines every
morphism. Its restriction preserves the QFT, including parity since the
twist is a morphism. Totality of arrows from the original labels makes
this restriction injective. The converse uses the diagonal action.
-/

@[expose] public noncomputable section

open CategoryTheory
namespace Wormholes.TracePairingData.CBU

open scoped CBUvN

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {spatial : bordisms.SpatialData} {disjointUnion :
    bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {symmetricLaws : boundaryOps.SymmetricLaws} {boundaryGeometry : boundaryOps.BoundaryGeometry}
  {𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction}
  {sectors : SectorRepresentatives bordisms partitionFunction
    symmetricLaws.toGluingIdentities.presentation.traceFolds}
  {tensorators : symmetricLaws.TensoratorMatrices sectors}
  {X Y : CBU.{h} bordisms partitionFunction symmetricLaws.toGluingIdentities.presentation.traceFolds}
  {A B : Obj}

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000

local notation "traceFolds" => symmetricLaws.toGluingIdentities.presentation.traceFolds
local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "ι[" X "]" => embedding.obj d[X]
local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵obj" => extendedSpace sectors cylinders
local notation "π₀" => extendedPair symmetricLaws sectors tensorators
local notation "fermionGrading" => extendedGrade symmetricLaws boundaryGeometry sectors
local infixr:70 " ⊠ " => CBU.tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing

attribute [local irreducible] embedding extendedMap extendedPair extendedGrade

variable (symmetricLaws sectors tensorators) in
/-- The unitary natural automorphisms preserve 1 ∈ ℂ and all
completed tensorators. Naturality includes the completed twist. -/
def fiberSystem : SymmetrySystem (CBU.{h} bordisms partitionFunction traceFolds) (fun X => ↥(𝒵obj X)) where
  unitObject := ι[spatial.empty]
  unitVector := (extendedUnitaryAtEmpty sectors cylinders spatial).symm 1
  OperatorIndex X Y := X ⟶ Y
  op := extendedMap sectors cylinders
  Tensor := CBU.{h} bordisms partitionFunction traceFolds × CBU.{h} bordisms partitionFunction traceFolds
  left := Prod.fst
  right := Prod.snd
  output := fun p => p.1 ⊠ p.2
  tensor := fun p z => (π₀ p.1 p.2).pure z.1 z.2
  continuous_tensor := fun _ => by fun_prop

namespace FiberRestriction

variable (e : FiberRestriction.{h} symmetricLaws boundaryGeometry sectors tensorators 𝒵) (J :
  (𝒵.analyticModel symmetricLaws boundaryGeometry).symmetryExtension)

local notation "Γ" => QFTWithCylinderIdentities.Aut (Realization.toQFTWithCylinderIdentities
  (𝒵.analyticModel symmetricLaws boundaryGeometry))
local notation "ρ" => e.action J

attribute [local irreducible] action

theorem fiber_natural (g : (fiberSystem.{h} symmetricLaws sectors tensorators).Aut) (f : X ⟶ Y) (x : 𝒵obj X) :
    g.val Y (𝒵map f x) = 𝒵map f (g.val X x) :=
  g.property.2.1 X Y f x

theorem fiber_even (g : (fiberSystem.{h} symmetricLaws sectors tensorators).Aut) (x : 𝒵obj X) :
    g.val X ((fermionGrading X).parity x) = (fermionGrading X).parity (g.val X x) := by
  rw [extendedGrade_apply, extendedGrade_apply, fiber_natural]

/-- Restriction to a geometric object, using its comparison unitary. -/
def restricted (g : (fiberSystem.{h} symmetricLaws sectors tensorators).Aut) (A : Obj) :
    𝒵.evolution.stateSpace A ≃ₗᵢ[ℂ] 𝒵.evolution.stateSpace A :=
  ((e.val A).symm.trans (g.val ι[A])).trans (e.val A)

theorem restricted_on_embedding (g : (fiberSystem.{h} symmetricLaws sectors tensorators).Aut) (x : 𝒵obj ι[A]) :
    e.restricted g A (e.val A x) = e.val A (g.val ι[A] x) := by
  simp only [restricted, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]

theorem restricted_mem (g : (fiberSystem.{h} symmetricLaws sectors tensorators).Aut) :
    (𝒵.evolution.symmetrySystem 𝒵.gradedFactorization.constraints).Compatible (e.restricted g) := by
  apply (𝒵.gradedFactorization.compatible_iff _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← e.preservesUnit, e.restricted_on_embedding]
    exact congrArg (e.val _) g.property.1
  · intro A B f x
    obtain ⟨x,rfl⟩ := (e.val A).surjective x
    rw [← e.bordism, e.restricted_on_embedding, fiber_natural, e.bordism, e.restricted_on_embedding]
  · intro A x
    obtain ⟨x,rfl⟩ := (e.val A).surjective x
    change e.restricted g A ((𝒵.grade A).parity (e.val A x)) =
      (𝒵.grade A).parity (e.restricted g A (e.val A x))
    rw [← e.parity, e.restricted_on_embedding, fiber_even, e.parity, e.restricted_on_embedding]
  · intro A B x y
    obtain ⟨x,rfl⟩ := (e.val A).surjective x
    obtain ⟨y,rfl⟩ := (e.val B).surjective y
    change e.restricted g (disjointUnion.obj A B) (𝒵.tensor A B (HilbertTensor.pure (e.val A x) (e.val B y))) =
      𝒵.tensor A B (HilbertTensor.pure (e.restricted g A (e.val A x)) (e.restricted g B (e.val B y)))
    have hg : g.val (ι[A] ⊠ ι[B]) ((π₀ ι[A] ι[B]).pure x y) =
        (π₀ ι[A] ι[B]).pure (g.val ι[A] x) (g.val ι[B] y) :=
      g.property.2.2 (ι[A],ι[B]) x y
    rw [← e.tensor, e.restricted_on_embedding, fiber_natural, hg, e.tensor,
      e.restricted_on_embedding, e.restricted_on_embedding]

/-- A QFT symmetry extends to the entire completed category. -/
def extendAut : Γ →* (fiberSystem.{h} symmetricLaws sectors tensorators).Aut where
  toFun g := ⟨fun X => ρ X g, e.action_fixes_one J g,
    fun _ _ f x => e.action_natural J f g x,
    fun _ x y => e.action_pair J g x y⟩
  map_one' := by
    apply Subtype.ext
    funext X
    exact map_one (ρ X)
  map_mul' g k := by
    apply Subtype.ext
    funext X
    exact map_mul (ρ X) g k

theorem extendAut_on_embedding (g : Γ) (x : 𝒵obj ι[A]) :
    e.val A ((e.extendAut J g).val ι[A] x) = g.val A (e.val A x) :=
  e.action_on_embedding J g x

/-- Restrict any natural tensor symmetry along the geometric embedding. -/
def restrictAut (g : (fiberSystem.{h} symmetricLaws sectors tensorators).Aut) : Γ :=
  ⟨e.restricted g, e.restricted_mem g⟩

theorem restrict_extendAut (g : Γ) : e.restrictAut (e.extendAut J g) = g := by
  apply Subtype.ext
  funext A
  apply LinearIsometryEquiv.ext
  intro x
  obtain ⟨x,rfl⟩ := (e.val A).surjective x
  exact (e.restricted_on_embedding _ x).trans (e.extendAut_on_embedding J g x)

theorem fiber_ext {g k : (fiberSystem.{h} symmetricLaws sectors tensorators).Aut}
    (agree : ∀ (A : Obj) (x : 𝒵obj ι[A]), g.val ι[A] x = k.val ι[A] x) : g = k := by
  apply Subtype.ext
  funext X
  have h₀ : (g.val X).toLinearIsometry.toContinuousLinearMap =
      (k.val X).toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (incomingVector_dense sectors cylinders X))
    rintro _ ⟨a,rfl⟩
    change g.val X (𝒵map a.hom a.vec) = k.val X (𝒵map a.hom a.vec)
    rw [fiber_natural, fiber_natural, agree a.manifold a.vec]
  exact LinearIsometryEquiv.ext fun x => DFunLike.congr_fun h₀ x

theorem extend_restrictAut (g : (fiberSystem.{h} symmetricLaws sectors tensorators).Aut) :
    e.extendAut J (e.restrictAut g) = g := by
  apply fiber_ext
  intro A x
  apply (e.val A).injective
  exact (e.extendAut_on_embedding J (e.restrictAut g) x).trans (e.restricted_on_embedding g x)

theorem continuous_extendAut : Continuous (e.extendAut J) := by
  apply (fiberSystem.{h} symmetricLaws sectors tensorators).coordinates_isEmbedding.continuous_iff.mpr
  apply continuous_pi
  rintro ⟨tag, X, x⟩
  cases tag with
  | false => exact e.action_continuous J x
  | true =>
    have hc := (e.action_continuous J x).comp (continuous_inv : Continuous (fun g : Γ => g⁻¹))
    apply hc.congr
    intro g
    change ρ X (g⁻¹) x = (ρ X g).symm x
    rw [map_inv]
    rfl

/-- With pointwise convergence on both sides, the full symmetry group
of the boundary theory is the automorphism group of its fiber functor. -/
def autEquiv : Γ ≃ₜ* (fiberSystem.{h} symmetricLaws sectors tensorators).Aut := by
  let _ : CompactSpace Γ := (𝒵.analyticModel symmetricLaws
    boundaryGeometry).toQFTWithCylinderIdentities.compact_aut
  let f : Γ ≃ (fiberSystem.{h} symmetricLaws sectors tensorators).Aut :=
    ⟨e.extendAut J, e.restrictAut, e.restrict_extendAut J, e.extend_restrictAut J⟩
  have hc : Continuous f := e.continuous_extendAut J
  exact ContinuousMulEquiv.mk' hc.homeoOfEquivCompactToT2 (e.extendAut J).map_mul'

theorem autEquiv_apply (g : Γ) (x : 𝒵obj X) : (e.autEquiv J g).val X x = ρ X g x := rfl

end FiberRestriction
end Wormholes.TracePairingData.CBU
