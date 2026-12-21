module

public import Wormholes.BUBarBoundaryMap
public import Wormholes.BUExtendedAntiunitaryDouble
public import Wormholes.BUExtendedIncoming
public import Wormholes.BUExtendedUnitary

/-!
# The action of 𝒯̂ on vectors from spatial manifolds

For a morphism f from A to X in 𝒞_BU and a vector on A, apply
𝒯̂_A to the vector and then apply the map induced by f̄. Inner
products of two such vectors reduce to a morphism between the two
spatial manifolds, so naturality in 𝒞_BU^vN suffices.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

variable (tensorators : symmetricLaws.TensoratorMatrices sectors)
  (hT : tensorators ∈ symmetricLaws.coherentTensorators sectors boundaryGeometry.unitorLaws
  boundaryGeometry.twistLaws)
variable {A B : Obj}

local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵obj" => extendedSpace sectors cylinders
local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "ι[" X "]" => embedding.obj d[X]
local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws
local notation "r[" A "]" => eqToIso (barObject_embedding symmetricLaws boundaryGeometry partitionFunction
  traceFolds A)
local notation "𝒯̂" => extended𝒯 symmetricLaws boundaryGeometry sectors tensorators hT

attribute [local irreducible] embedding extendedMap extended𝒯 barMap barObject

variable {X Y : CBU.{w} bordisms partitionFunction traceFolds}

def manifold𝒯 (A : Obj) :
    𝒵obj (embedding.{w}.obj d[A]) ≃ₗᵢ⋆[ℂ] 𝒵obj (conjugateObj ι[A]) :=
  (𝒯̂ A).trans (extendedUnitary sectors cylinders r[A] (barObject_embedding_unitary symmetricLaws
    boundaryGeometry partitionFunction traceFolds A)).symm

local notation "t" => manifold𝒯 symmetricLaws boundaryGeometry sectors tensorators hT

theorem manifold𝒯_apply (A : Obj) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    t A x = 𝒵map r[A].inv (𝒯̂ A x) := rfl

theorem manifold𝒯_restrict (A : Obj) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    𝒵map r[A].hom (t A x) = 𝒯̂ A x :=
  (extendedUnitary sectors cylinders r[A] (barObject_embedding_unitary symmetricLaws boundaryGeometry
    partitionFunction traceFolds A)).apply_symm_apply _

attribute [local irreducible] manifold𝒯

attribute [local irreducible] CBU.instCategory

local notation "m[" U "," V "," a "]" => embedding.map (X := d[U]) (Y := d[V]) a

theorem manifold𝒯_double (a : vNHom partitionFunction traceFolds A B)
    (x : 𝒵obj (embedding.{w}.obj d[A])) :
    𝒵map (conjugateMap m[A,B,a]) (t A x) = t B (𝒵map m[A,B,a] x) := by
  rw [manifold𝒯_apply, manifold𝒯_apply]
  exact (extendedMap_iso_inv sectors cylinders r[B] r[A] _ _
    (barObject_embedding_natural symmetricLaws boundaryGeometry partitionFunction traceFolds a) (𝒯̂ A x)).trans
      (congrArg (𝒵map r[B].inv) (extended𝒯_double symmetricLaws boundaryGeometry sectors tensorators hT a x))

private theorem along_map {D : Type*} (p : D → Prop) {a b : D} (h : a = b)
    (ha : p a) : p b := h ▸ ha

attribute [local semireducible] CBU.instCategory

theorem manifold𝒯_natural (f : embedding.{w}.obj d[A] ⟶ embedding.obj d[B])
    (x : 𝒵obj (embedding.{w}.obj d[A])) :
    𝒵map (conjugateMap f) (t A x) = t B (𝒵map f x) :=
  along_map (fun u : embedding.{w}.obj d[A] ⟶ embedding.obj d[B] =>
    𝒵map (conjugateMap u) (t A x) = t B (𝒵map u x))
    (embedding.{w}.map_preimage (X := d[A]) (Y := d[B]) f)
    (manifold𝒯_double symmetricLaws boundaryGeometry sectors tensorators hT (A := A) (B := B)
      (embedding.{w}.preimage f) x)

def conjugateIncoming (X : CBU.{w} bordisms partitionFunction traceFolds) (a : Incoming sectors cylinders X) :
    𝒵obj (conjugateObj X) :=
  𝒵map (conjugateMap a.hom) (t a.manifold a.vec)

theorem conjugateIncoming_gram (a b : Incoming sectors cylinders X) :
    inner ℂ (conjugateIncoming symmetricLaws boundaryGeometry sectors tensorators hT X a)
      (conjugateIncoming symmetricLaws boundaryGeometry sectors tensorators hT X b) =
      inner ℂ (incomingVector sectors cylinders X b) (incomingVector sectors cylinders X a) := by
  unfold conjugateIncoming incomingVector
  rw [extendedMap_inner, ← barMap_dagger, ← barMap_comp, manifold𝒯_natural,
    antiunitary_inner_map, extendedMap_comp, ContinuousLinearMap.comp_apply,
    extendedMap_dagger, ContinuousLinearMap.adjoint_inner_right]

end Wormholes.TracePairingData.CBU
