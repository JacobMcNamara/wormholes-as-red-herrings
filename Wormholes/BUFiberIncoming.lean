module

public import Wormholes.BUFiberDouble
public import Wormholes.BUExtendedIncoming
public import WStar.HilbertActionContinuous

/-!
# Boundary comparison and its matrix coefficients on arbitrary summands
-/

@[expose] public noncomputable section

open CategoryTheory
namespace Wormholes.TracePairingData.CBU.FiberRestriction

open scoped CBU CBUvN

universe w h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {symmetricLaws : boundaryOps.SymmetricLaws} {boundaryGeometry : boundaryOps.BoundaryGeometry}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds} {tensorators :
    symmetricLaws.TensoratorMatrices sectors}
  {𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction} (e : FiberRestriction.{w} symmetricLaws
    boundaryGeometry sectors tensorators 𝒵)
  (L : ∀ A B, 𝒵.evolution.HomKetData A B) {A B : Obj}

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000

local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "ι[" X "]" => embedding.obj d[X]
local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵ᵛᴺ" => EuclideanEvolution.qftOnVn traceFolds L
attribute [local irreducible] embedding extendedMap regularAction

open TauCeti
variable (J : WStar.Extension presentation WStar.Hilbert.presentation embedding.{w}
    (EuclideanEvolution.qftOnVn traceFolds L)) {X Y : CBU.{w} bordisms partitionFunction traceFolds}

def onManifold (A : Obj) : extendedSpace sectors cylinders ι[A] ≃ₗᵢ[ℂ] J.functor.obj ι[A] :=
  (e.val A).trans (J.restrictionUnitary d[A])

theorem onManifold_natural (f : ι[A] ⟶ ι[B]) (x : extendedSpace sectors cylinders ι[A]) :
    e.onManifold L J B (𝒵map f x) = J.functor.map f (e.onManifold L J A x) := by
  obtain ⟨u,rfl⟩ := embedding.map_surjective f
  change J.restrictionUnitary d[B] (e.val B (𝒵map (embedding.map u) x)) =
    J.functor.map (embedding.map u) (J.restrictionUnitary d[A] (e.val A x))
  rw [e.double L]
  have nat (y : (𝒵ᵛᴺ).obj d[A]) :
      J.restrictionUnitary d[B] ((𝒵ᵛᴺ).map u y) =
        J.functor.map (embedding.map u) (J.restrictionUnitary d[A] y) := by
    simp only [WStar.Extension.restrictionUnitary, HilbertCat.linearIsometryEquivOfUnitary_apply]
    exact congrArg (fun v : (𝒵ᵛᴺ).obj d[A] ⟶ J.functor.obj ι[B] => v y)
      (J.restriction.hom.naturality u)
  exact nat _

def comparisonVector (X : CBU.{w} bordisms partitionFunction traceFolds) (a : Incoming sectors cylinders X) :
    J.functor.obj X :=
  J.functor.map a.hom (e.onManifold L J a.manifold a.vec)

theorem comparisonVector_density (X : CBU.{w} bordisms partitionFunction traceFolds) :
    (Submodule.span ℂ (Set.range (e.comparisonVector L J X))).topologicalClosure = ⊤ := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mp
  apply (WStar.Generates.dense_range embedding_generates J.normal X).mono
  apply SetLike.coe_subset_coe.mpr
  apply Submodule.span_mono
  rintro _ ⟨⟨A⟩,f,x,rfl⟩
  obtain ⟨y,rfl⟩ := (e.onManifold L J A).surjective x
  exact ⟨⟨A,f,y⟩,rfl⟩

theorem comparisonVector_gram (a b : Incoming sectors cylinders X) :
    inner ℂ (incomingVector sectors cylinders X a) (incomingVector sectors cylinders X b) =
      inner ℂ (e.comparisonVector L J X a) (e.comparisonVector L J X b) := by
  unfold incomingVector comparisonVector
  rw [extendedMap_inner, ← (e.onManifold L J b.manifold).inner_map_map, e.onManifold_natural L J,
    J.functor.map_comp]
  erw [J.functor.map_dagger]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

end Wormholes.TracePairingData.CBU.FiberRestriction
