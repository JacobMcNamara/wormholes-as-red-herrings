module

public import Wormholes.SpatialBordismGluing
public import Wormholes.SpatialOutwardThermofield

/-!
# Thermofield doubles in 𝒞_BU from gluing by pushouts

The same gluing data give the tensor identities and both cylinder
comparisons. The result holds for any choice of representatives of
the simple sectors.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_id pair_comp)
universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B X Y : Boundary.{w} Component} {T U : E}

variable {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}

universe i j
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {M N Q S : E}

open ComponentMaps

namespace Realization

variable {regionData : Realization boundaryFunctor componentFunctor} {forgetArrow :
  ForgetArrowOfTime hermitianData componentFunctor}
  {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
    (Boundary.map hermitianData.bar)}
variable {unionData : Union boundaryFunctor}

namespace Assembly

open TracePairingData TracePairingData.CBU

universe z y n

variable {Closed : Type z} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  (assembly : regionData.Assembly forgetArrow hermitianLaws regionConjugation unionData)
    (C₀ : assembly.ClosedModel Closed)
  (K : (assembly.bordismGluing C₀).bordisms.Cylinders) (ht : K.Thermal) (hc :
    (assembly.bordismGluing C₀).Stable K)
  (partitionFunction : PartitionFunction (assembly.bordismGluing C₀).bordisms.reflection)

local notation "E₀" => BordismGluing.geometry (assembly.bordismGluing C₀) K ht hc (assembly.coherent C₀)
local notation "bordismDiagrams" => Bordisms.BordismIdentities.diagrams
  (BordismGluing.bordismIdentities (assembly.bordismGluing C₀) K ht hc (assembly.coherent C₀)
    (assembly.cylinderContractions C₀ K ht hc))

variable {partitionFunction} {d : (assembly.bordismGluing C₀).bordisms.tracePairingData.TraceFolds}
  (sectors : SectorRepresentatives (assembly.bordismGluing C₀).bordisms.tracePairingData partitionFunction d)

attribute [local irreducible] embedding extendedMap extendedBoundary
  directSum𝒯 SectorRepresentatives.fiberOp extended𝒯 restrictedPair extendedUnitaryAtEmpty cylinderVector

local notation "symmetricLaws" => Bordisms.Diagrams.laws (bordismDiagrams)
local notation "collars" => K.collars ht
local notation "kets" => K.ketBordisms ht (BordismGluing.conjugation (assembly.bordismGluing C₀) K hc)
local notation "d[" X "]" => (⟨X⟩ : CBUvN (Bordisms.tracePairingData (BordismGluing.bordisms
  (assembly.bordismGluing C₀))) partitionFunction d)
local notation "𝒵obj" => extendedSpace sectors (collars)
local notation "𝒵map" => extendedMap sectors (collars)
local notation "ι[" f "]" => embedding.map (vNOfBordism partitionFunction d f)

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 500000 in
theorem completed_reconstruction :
    ∃ (p : (symmetricLaws).TensoratorMatrices sectors) (hp : p ∈ (symmetricLaws).coherentTensorators sectors (E₀).unitorLaws
      (E₀).twistLaws),
      ExtendedCoherence.{n} (symmetricLaws) (E₀) sectors p ∧
      (∀ A : Boundary.{w} Component, ∃ (I : Set (sectors.extendedHilbert (collars) A))
        (a : HilbertBasis I ℂ (𝒵obj (embedding.{n}.obj d[A]))) (energy : I → ℝ),
        (∀ r s, 0 < s → 𝒵map ι[K.cyl A s] (a r) = (Real.exp (-s * energy r) : ℂ) • a r) ∧
        ∀ β : ℝ, 0 < β →
          ∀ J : 𝒵obj (embedding.{n}.obj d[A]) ≃ₗᵢ⋆[ℂ] 𝒵obj (embedding.{n}.obj d[(kets).bar A]),
          HasSum (fun r => (Real.exp (-(β / 2) * energy r) : ℂ) •
            (restrictedPair (symmetricLaws) sectors p A ((kets).bar A)).pure (a r) (J (a r)))
            (cylinderVector sectors (assembly.bordismGluing C₀).bordisms.spatial (collars) (kets) A (β / 2)) ↔
              J = extended𝒯 (symmetricLaws) (E₀) sectors p hp A) ∧
      ∀ (A : Boundary.{w} Component) (x : 𝒵obj (embedding.{n}.obj d[A])),
        HEq (extended𝒯 (symmetricLaws) (E₀) sectors p hp ((kets).bar A) (extended𝒯 (symmetricLaws) (E₀) sectors p hp A x)) x :=
  (assembly.bordismGluing C₀).completed_tfd K ht hc (assembly.coherent C₀)
    (assembly.cylinderContractions C₀ K ht hc) sectors

end Assembly

end Realization

end Wormholes.Spatial.Germ.Outward
