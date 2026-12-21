module

public import Wormholes.BUExtendedIncoming
public import Wormholes.BUBarTwiceBoundary

/-!
# Conjugates of incoming vectors are total

Every label of the conjugated object is the conjugate of a label of the
original object. Fullness of conjugation on arrows and surjectivity of
the boundary antiunitaries therefore recover every vector from a label.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 230000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (X : CBU.{w} bordisms partitionFunction traceFolds)

local notation "d[" A "]" => (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws
local notation "𝒵obj" => extendedSpace sectors cylinders
local notation "𝒵map" => extendedMap sectors cylinders

attribute [local irreducible] embedding extendedMap barMap unbarMap barObject

variable (t : (A : Obj) → (extendedSpace sectors cylinders (embedding.{w}.obj (⟨A⟩ :
  CBUvN bordisms partitionFunction traceFolds)) ≃ₗᵢ⋆[ℂ]
    extendedSpace sectors cylinders (barObject symmetricLaws boundaryGeometry.unitorLaws (embedding.{w}.obj
      (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)))))

private theorem barIncoming_lift (A : Obj) (f : embedding.{w}.obj d[kets.bar A] ⟶ conjugateObj X)
    (x : 𝒵obj (embedding.{w}.obj d[kets.bar A])) :
    𝒵map f x ∈ Set.range (fun a : Incoming sectors cylinders X => 𝒵map (conjugateMap a.hom)
      (t a.manifold a.vec)) := by
  let e := eqToIso (barObject_embedding.{w} symmetricLaws boundaryGeometry partitionFunction traceFolds A)
  obtain ⟨v, hv⟩ := (t A).surjective (𝒵map e.inv x)
  refine ⟨⟨A, unbarMap symmetricLaws boundaryGeometry.unitorLaws (e.hom ≫ f), v⟩, ?_⟩
  change 𝒵map (conjugateMap (unbarMap symmetricLaws boundaryGeometry.unitorLaws (e.hom ≫ f))) (t A v) = 𝒵map f x
  rw [barMap_unbarMap, hv, ← ContinuousLinearMap.comp_apply, ← extendedMap_comp,
    Iso.inv_hom_id_assoc]

attribute [local semireducible] barObject

theorem barIncoming_total :
    (Submodule.span ℂ (Set.range (fun a : Incoming sectors cylinders X =>
      𝒵map (conjugateMap a.hom) (t a.manifold a.vec)))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  suffices (Submodule.span ℂ (Set.range (fun a : Incoming sectors cylinders X =>
      𝒵map (conjugateMap a.hom) (t a.manifold a.vec))))ᗮ = ⊥ by
    rw [this, Submodule.bot_orthogonal_eq_top]
  apply eq_bot_iff.mpr
  intro z hz
  apply extendedManifold_total sectors cylinders (conjugateObj X) z
  intro i
  apply extendedMap_inner_zero
  intro x
  exact (Submodule.mem_orthogonal _ _).mp hz _ (Submodule.subset_span
    (barIncoming_lift symmetricLaws boundaryGeometry sectors X t (X.ambient.summand i)
      ((conjugateObj X).summandToImage i) x))

end Wormholes.TracePairingData.CBU
