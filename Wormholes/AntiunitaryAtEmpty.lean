module

public import Wormholes.BordismAntiunitary

/-!
# The canonical antiunitary on the empty boundary
-/

@[expose] public noncomputable section

namespace Wormholes

open CategoryTheory Spatial Spatial.Germ.Outward
universe y w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B : Boundary.{w} Component}

local notation "emptyBoundary" => Boundary.empty Component
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

namespace UnitaryBordism

variable (unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData)

namespace Cylinders

open TracePairingData
variable {unitaryBordisms} (cylinders : unitaryBordisms.Cylinders) [TopologicalSpace unitaryBordisms.Closed]
  (ht : cylinders.Thermal)
  (partitionFunction : PartitionFunction unitaryBordisms.bordisms.reflection)

local notation "bordismIdentities" => cylinders.diagrams ht

variable {cylinders ht partitionFunction}

variable (𝒵 : cylinders.Theory.{y} ht partitionFunction)

set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 70000

/-- The positive ket convention fixes the matrix coefficients of every arrow. -/
theorem 𝒯_matrix_coeff (f : BordismIsoClass boundaryFunctor hermitianData A B) (x : 𝒵.evolution.stateSpace A)
    (y : 𝒵.evolution.stateSpace B) :
    inner ℂ y (𝒵.evolution.op f x) =
      inner ℂ (𝒵.pure B (conjugateBoundary A) y (𝒯 𝒵 A x)) (𝒵.evolution.op (ketBordism hermitianData A B f)
        𝒵.evolution.one) := by
  let W := (bordismIdentities).laws.toGluingIdentities.isomorphismsOnCylinders
  let M := (𝒵.toQFTWithBilinearTensorMap.toQFTWithSpinStatistics W (cylinders.geometry
    ht).twistLaws).realization W
  exact (M.presentation A B).matrix_coeff f x y

/-- The two boundary identifications agree because the empty boundary has no components. -/
private theorem ketBordism_empty (f : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary)
    (emptyBoundary)) :
    ketBordism hermitianData (emptyBoundary) (emptyBoundary) f = relabelOutgoing hermitianData (Boundary.unitL
      (conjugateBoundary (emptyBoundary)))
      (relabelOutgoing hermitianData (eqToHom (Boundary.map_empty hermitianData.bar).symm) f) := by
  rw [outgoing_comp, Germ.Outward.ketBordism, relabelOutgoing]
  apply congrArg (fun u => relabelBoundary u f)
  apply Boundary.carry_injective
  ext1 i
  rcases i.1 with j | j <;> exact PEmpty.elim j

/-- The antiunitary maps the distinguished unit vector to the distinguished
unit vector, with only the canonical identification of the empty family. -/
theorem 𝒯_one :
    𝒯 𝒵 (emptyBoundary) 𝒵.evolution.one = 𝒵.map (eqToHom (Boundary.map_empty hermitianData.bar).symm)
      𝒵.evolution.one := by
  let f : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) (emptyBoundary) :=
    unitaryBordisms.asArrow 1
  have hf (x : 𝒵.evolution.stateSpace (emptyBoundary)) : 𝒵.evolution.op f x = x := by
    erw [𝒵.evolution.scalar]
    change (partitionFunction.ζ 1 • ContinuousLinearMap.id ℂ _) x = _
    rw [map_one, one_smul, ContinuousLinearMap.id_apply]
  apply ext_inner_left ℂ
  intro z
  obtain ⟨x,rfl⟩ := (𝒯 𝒵 (emptyBoundary)).surjective z
  have h := 𝒯_matrix_coeff 𝒵 f x 𝒵.evolution.one
  rw [hf, ketBordism_empty] at h
  erw [𝒵.post, 𝒵.post, hf, ← 𝒵.unitL] at h
  have hl := (𝒵.map ((cylinders.ops ht).unitL (conjugateBoundary (emptyBoundary)))).inner_map_map (𝒯 𝒵
    (emptyBoundary) x)
    (𝒵.map (eqToHom (Boundary.map_empty hermitianData.bar).symm) 𝒵.evolution.one)
  let W := (bordismIdentities).laws.toGluingIdentities.isomorphismsOnCylinders
  let M := (𝒵.toQFTWithBilinearTensorMap.toQFTWithSpinStatistics W (cylinders.geometry
    ht).twistLaws).realization W
  exact (M.inner_𝒯 (emptyBoundary) x 𝒵.evolution.one).trans (h.trans hl)

end Cylinders
end UnitaryBordism
end Wormholes
