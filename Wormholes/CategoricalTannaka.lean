module

public import Wormholes.CategoricalReconstruction
public import Wormholes.SuperRepEquivalence
public import Wormholes.TannakaTensor
public import Wormholes.TannakaSectors
public import Wormholes.TannakaSymmetry

/-!
# Concrete Tannaka reconstruction for 𝒞_BU (Theorem 9.6)

For a QFT with partition function ζ, let G be its maximal unitary
symmetry group under which all sources are neutral. We identify G
as a topological group with Aut^{⊗,†}(𝒵) in (9.13), where 𝒵 is
the fiber functor on 𝒞_BU. Its canonical lift 𝒵_G in (9.18)
is an equivalence of symmetric W*-tensor categories with sRep(G).
The central element (−1)^F acts by θ̂_B on the QFT
Hilbert space, and the μ-sectors correspond to irreducible
unitary super-representations.
-/

@[expose] public noncomputable section

open CategoryTheory SuperHilbert

namespace Wormholes.TracePairingData

open scoped CBU CBUvN

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {spatial : bordisms.SpatialData} {disjointUnion :
    bordisms.TensorData} {cylinders₁ : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders₁} {boundaryOps : BoundaryOps kets}
  {symmetricLaws : boundaryOps.SymmetricLaws} {boundaryGeometry : boundaryOps.BoundaryGeometry}
  {𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction}

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 80000

namespace CBU.FiberRestriction

variable {sectors : SectorRepresentatives bordisms partitionFunction
  symmetricLaws.toGluingIdentities.presentation.traceFolds}
  {tensorators : symmetricLaws.TensoratorMatrices sectors} (e : FiberRestriction.{h} symmetricLaws
    boundaryGeometry sectors tensorators 𝒵)
  (symmetryExtension : (𝒵.analyticModel symmetricLaws boundaryGeometry).symmetryExtension)

local notation "traceFolds" => symmetricLaws.toGluingIdentities.presentation.traceFolds

include e in
theorem superRepEquivalence (hT : ExtendedCoherence.{h} symmetricLaws boundaryGeometry sectors tensorators) :
    letI : MonoidalCategory (CBU.{h} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    letI : SymmetricCategory (CBU.{h} bordisms partitionFunction traceFolds) :=
      symmetric symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    SuperRepEquivalence presentation (Realization.repEquivalence symmetryExtension)
      𝒵.gradedFactorization.paritySymmetry 𝒵.gradedFactorization.paritySymmetry_mul_self := by
  let : MonoidalCategory (CBU.{h} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  let : SymmetricCategory (CBU.{h} bordisms partitionFunction traceFolds) :=
    symmetric symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  exact superRepEquivalence_of_tensor presentation (Realization.repEquivalence symmetryExtension)
    _ _ (Realization.liftToRep_normal symmetryExtension) (Realization.repInverse_normal symmetryExtension)
    (Realization.repUnit_unitary symmetryExtension) (Realization.repCounit_unitary symmetryExtension)
    (Realization.repTensorLaws symmetryExtension symmetricLaws boundaryGeometry) (Realization.repTensorAction symmetryExtension symmetricLaws
      boundaryGeometry)
    (e.representationTensor symmetryExtension hT)

end CBU.FiberRestriction
end Wormholes.TracePairingData

namespace Wormholes.UnitaryBordism.Cylinders

open Spatial Spatial.Germ.Outward TracePairingData
open scoped TracePairingData.CBU TracePairingData.CBUvN

universe y w u v i j
variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData} {cylinders₂ : unitaryBordisms.Cylinders}
    [TopologicalSpace unitaryBordisms.Closed]
  {ht : cylinders₂.Thermal} {partitionFunction : PartitionFunction unitaryBordisms.bordisms.reflection}

local notation "bordismIdentities" => cylinders₂.diagrams ht

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000

/-- Theorem 9.6 for the baby universe category, including the
identification of G and the characterization of μ-sectors.
We take direct sums in the universe of the representations. -/
def ConcreteTannaka (𝒵 : cylinders₂.Theory.{y} ht partitionFunction) : Prop :=
    let symmetricLaws := (bordismIdentities).laws
    let boundaryGeometry := cylinders₂.geometry ht
    letI : MonoidalCategory (cylinders₂.BabyUniverse.{y} ht partitionFunction) :=
      CBU.monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    letI : SymmetricCategory (cylinders₂.BabyUniverse.{y} ht partitionFunction) :=
      CBU.symmetric symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    ∃ symmetryExtension : (𝒵.analyticModel symmetricLaws boundaryGeometry).symmetryExtension,
      SuperRepEquivalence CBU.presentation (Realization.repEquivalence symmetryExtension)
        𝒵.gradedFactorization.paritySymmetry 𝒵.gradedFactorization.paritySymmetry_mul_self ∧
      (∀ X, CBU.IsSector X ↔ ((Realization.repEquivalence symmetryExtension).functor.obj X).Irreducible) ∧
      ∃ tensorators : symmetricLaws.TensoratorMatrices ((bordismIdentities).sectors partitionFunction),
        CBU.ExtendedCoherence.{y} symmetricLaws boundaryGeometry ((bordismIdentities).sectors partitionFunction) tensorators ∧
      ∃ e : CBU.FiberRestriction.{y} symmetricLaws boundaryGeometry ((bordismIdentities).sectors partitionFunction) tensorators 𝒵,
      ∃ ψ : 𝒵.Aut ≃ₜ* (CBU.fiberSystem.{y} symmetricLaws ((bordismIdentities).sectors partitionFunction) tensorators).Aut,
        ∀ g X x, (ψ g).val X x = e.action symmetryExtension X g x

theorem tannaka (𝒵 : cylinders₂.Theory.{y} ht partitionFunction) : ConcreteTannaka 𝒵 := by
  obtain ⟨tensorators,htensor,_,hall⟩ := (bordismIdentities).fiberRealization.{y,y} partitionFunction
  obtain ⟨e⟩ := hall 𝒵
  obtain ⟨symmetryExtension⟩ := (𝒵.analyticModel (bordismIdentities).laws (cylinders₂.geometry ht)).exists_symmetryExtension
  exact ⟨symmetryExtension, e.superRepEquivalence symmetryExtension htensor, Realization.sector_iff_irreducible symmetryExtension,
    tensorators,htensor,e,e.autEquiv symmetryExtension,fun g _ x => e.autEquiv_apply symmetryExtension g x⟩

/-- No realization or normal extension is input here. The symmetry group
belongs to the very theory whose closed values are ζ. -/
theorem exists_tannaka (cylinders₂ : unitaryBordisms.Cylinders) (ht : cylinders₂.Thermal)
    {ζ : unitaryBordisms.Closed → ℂ}
    (hζ : unitaryBordisms.Axioms ζ) :
    ∃ 𝒵 : cylinders₂.Theory.{max (w+1) u v i} ht hζ.partition,
      Canonical 𝒵 ∧ (∀ f : unitaryBordisms.Closed, 𝒵.evolution.emptyUnitary (𝒵.evolution.op
        (unitaryBordisms.asArrow f) 𝒵.evolution.one) = ζ f) ∧
      CompactSpace 𝒵.Aut ∧ T2Space 𝒵.Aut ∧ IsTopologicalGroup 𝒵.Aut ∧ ConcreteTannaka 𝒵 := by
  have h := (theorem_1_1.{max (w+1) u v i,0,0} cylinders₂ ht hζ).2
  obtain ⟨𝒵,can,values⟩ := h.existence
  obtain ⟨c,t,g,_⟩ := h.invariance 𝒵
  exact ⟨𝒵,can,values,c,t,g,tannaka 𝒵⟩

end Wormholes.UnitaryBordism.Cylinders
