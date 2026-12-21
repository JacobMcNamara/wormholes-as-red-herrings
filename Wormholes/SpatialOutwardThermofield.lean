module

public import Wormholes.SpatialOutwardReconstruction
public import Wormholes.BUThermofieldExistence

/-!
# The thermofield double and the square of 𝒯̂_B

The same fiber functor gives the extended Hilbert spaces and
the antiunitary 𝒯̂_B : ℋ̃_B ⟶ ℋ̃_B̄. The ket of C_B(β) for any
β > 0 determines 𝒯̂_B. On every vector 𝒯̂_B̄ 𝒯̂_B = 1, as in
Definition 4.6, footnote 27.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_trans pair_id pair_comp swap_trans swap_square
  appendEmpty appendEmpty_natural map_empty map_sum map_involutive_obj)
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B U V X Y : Boundary.{w} Component}


variable {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar)}

universe c
variable {unionData : Union boundaryFunctor} {Closed : Type c} [Star Closed] [CommMonoid Closed]

namespace BordismGluing

open TracePairingData
variable (gluing : BordismGluing hermitianData hermitianLaws regionConjugation unionData Closed)
variable [TopologicalSpace Closed] (K : gluing.bordisms.Cylinders) (ht : K.Thermal) (hc : gluing.Stable K)

variable (h : gluing.Coherent) (cylinderContractions : Bordisms.CylinderContractions (gluing.geometry K ht hc h))

local notation "geometryOfBoundaries" => gluing.geometry K ht hc h
local notation "bordismDiagrams" => Bordisms.BordismIdentities.diagrams (gluing.bordismIdentities K ht hc h
  cylinderContractions)

universe y z n

variable (partitionFunction : PartitionFunction gluing.bordisms.reflection)

open TracePairingData.CBU

variable {partitionFunction} {d : gluing.bordisms.tracePairingData.TraceFolds} (sectors :
  SectorRepresentatives gluing.bordisms.tracePairingData partitionFunction d)

attribute [local irreducible] embedding extendedMap extendedBoundary
  directSum𝒯 SectorRepresentatives.fiberOp extended𝒯 restrictedPair extendedUnitaryAtEmpty cylinderVector

local notation "symmetricLaws" => Bordisms.Diagrams.laws (bordismDiagrams)
local notation "collars" => K.collars ht
local notation "kets" => K.ketBordisms ht (gluing.conjugation K hc)
local notation "d[" X "]" => (⟨X⟩ : CBUvN gluing.bordisms.tracePairingData partitionFunction d)
local notation "𝒵obj" => extendedSpace sectors (collars)
local notation "𝒵map" => extendedMap sectors (collars)
local notation "ι[" f "]" => embedding.map (vNOfBordism partitionFunction d f)

include h cylinderContractions

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 500000 in
theorem completed_tfd :
    ∃ (p : (symmetricLaws).TensoratorMatrices sectors) (hp : p ∈ (symmetricLaws).coherentTensorators sectors
      (geometryOfBoundaries).unitorLaws (geometryOfBoundaries).twistLaws),
      ExtendedCoherence.{n} (symmetricLaws) (geometryOfBoundaries) sectors p ∧
      (∀ A : Boundary.{w} Component, ∃ (I : Set (sectors.extendedHilbert (collars) A))
        (a : HilbertBasis I ℂ (𝒵obj (embedding.{n}.obj d[A]))) (energy : I → ℝ),
        (∀ r s, 0 < s → 𝒵map ι[K.cyl A s] (a r) = (Real.exp (-s * energy r) : ℂ) • a r) ∧
        ∀ β : ℝ, 0 < β →
          ∀ J : 𝒵obj (embedding.{n}.obj d[A]) ≃ₗᵢ⋆[ℂ] 𝒵obj (embedding.{n}.obj d[(kets).bar A]),
          HasSum (fun r => (Real.exp (-(β / 2) * energy r) : ℂ) •
            (restrictedPair (symmetricLaws) sectors p A ((kets).bar A)).pure (a r) (J (a r)))
            (cylinderVector sectors gluing.bordisms.spatial (collars) (kets) A (β / 2)) ↔
              J = extended𝒯 (symmetricLaws) (geometryOfBoundaries) sectors p hp A) ∧
      ∀ (A : Boundary.{w} Component) (x : 𝒵obj (embedding.{n}.obj d[A])),
        HEq (extended𝒯 (symmetricLaws) (geometryOfBoundaries) sectors p hp ((kets).bar A) (extended𝒯 (symmetricLaws)
          (geometryOfBoundaries) sectors p hp A x)) x := by
  obtain ⟨p,hp,coh,thermal⟩ :=
    exists_extendedTFD.{n} (symmetricLaws) (geometryOfBoundaries) sectors (bordismDiagrams).dualityOnCylinderPairs
  exact ⟨p,hp,coh,thermal,fun A => Boundary.HermitianData.extended𝒯_square_eq_id
    (gluing.partialDuality K ht hc) rfl (geometryOfBoundaries) (gluing.compatible K ht hc h) A (bordismDiagrams) sectors p hp⟩

end BordismGluing

end Wormholes.Spatial.Germ.Outward
