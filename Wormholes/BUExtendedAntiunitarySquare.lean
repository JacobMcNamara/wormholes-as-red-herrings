module

public import Wormholes.BUExtendedAntiunitary
public import Wormholes.BUPostDoubleAction

/-!
# Testing the square of 𝒯̂ in the reconstructed QFT

The fiber functor is faithful. To test whether the square of 𝒯̂
acts by a given boundary isomorphism A ⟶ Ā̄, it therefore suffices
to compare the kets obtained from positive cylinders. Applying this
to the identification from A = Ā̄ tests whether 𝒯̂_Ā 𝒯̂_A = 1.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 165000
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
local notation "b[" f "]" => embedding.map (vNOfBordism partitionFunction traceFolds f)

attribute [local irreducible] embedding extendedMap extendedBoundary
  directSum𝒯 SectorRepresentatives.fiberOp extended𝒯

local notation "𝒯̂" => extended𝒯 symmetricLaws boundaryGeometry sectors tensorators hT

local notation "post" => symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds

theorem extendedPost_eq_iff (u v : boundaryOps.Iso A B) :
    (∀ x : 𝒵obj (embedding.{w}.obj d[A]),
      𝒵map (embedding.map (post u)) x = 𝒵map (embedding.map (post v)) x) ↔
    ∀ t, 0 < t → bordisms.ket partitionFunction (boundaryOps.post u (cylinders.cyl A t)) =
      bordisms.ket partitionFunction (boundaryOps.post v (cylinders.cyl A t)) := by
  constructor
  · intro h
    have he : embedding.{w}.map (post u) = embedding.{w}.map (post v) :=
      (extendedHom sectors cylinders _ _).injective (ContinuousLinearMap.ext h)
    have hp : post u = post v := embedding.{w}.map_injective he
    intro t _
    have hket := congrArg (fun f : d[A] ⟶ d[B] => f.val A (bordisms.ket partitionFunction (cylinders.cyl A
      t))) hp
    rw [symmetricLaws.ketBoundaryIsos.postArrow_val, symmetricLaws.ketBoundaryIsos.postArrow_val,
      symmetricLaws.ketBoundaryIsos.postFamily_ket, symmetricLaws.ketBoundaryIsos.postFamily_ket] at hket
    exact hket
  · intro h x
    rw [postArrow_eq_of_cylinders symmetricLaws (traceFolds := traceFolds) h]

theorem extended𝒯_square_eq_iff (A : Obj) (u : boundaryOps.Iso A (kets.bar (kets.bar A))) :
    (∀ x : 𝒵obj (embedding.{w}.obj d[A]),
      𝒯̂ (kets.bar A) (𝒯̂ A x) = 𝒵map (embedding.map (post u)) x) ↔
    ∀ t, 0 < t →
      bordisms.ket partitionFunction (boundaryOps.post (boundaryOps.double A) (cylinders.cyl A t)) =
        bordisms.ket partitionFunction (boundaryOps.post u (cylinders.cyl A t)) := by
  simp only [extended𝒯_square]
  exact extendedPost_eq_iff symmetricLaws sectors (boundaryOps.double A) u

def identityAlong (boundaryOps : BoundaryOps kets) (h : A = B) : boundaryOps.Iso A B := by
  subst B
  exact boundaryOps.ident A

theorem extendedPost_identity_iff (h : A = B)
    (x : 𝒵obj (embedding.{w}.obj d[A])) (y : 𝒵obj (embedding.{w}.obj d[B])) :
    HEq y x ↔ y = 𝒵map (embedding.map (post (identityAlong boundaryOps h))) x := by
  subst B
  change HEq y x ↔ y = 𝒵map (embedding.map (post (boundaryOps.ident A))) x
  rw [symmetricLaws.ketBoundaryIsos.postArrow_ident partitionFunction symmetricLaws.glue traceFolds
    symmetricLaws.posts, CategoryTheory.Functor.map_id, extendedMap_id,
    ContinuousLinearMap.id_apply, heq_eq_eq]

theorem extended𝒯_square_eq_id_iff (A : Obj) (h : A = kets.bar (kets.bar A)) :
    (∀ x : 𝒵obj (embedding.{w}.obj d[A]), HEq (𝒯̂ (kets.bar A) (𝒯̂ A x)) x) ↔
    ∀ t, 0 < t →
      bordisms.ket partitionFunction (boundaryOps.post (boundaryOps.double A) (cylinders.cyl A t)) =
      bordisms.ket partitionFunction (boundaryOps.post (identityAlong boundaryOps h) (cylinders.cyl A t)) := by
  refine Iff.trans ?_ (extended𝒯_square_eq_iff.{w} symmetricLaws boundaryGeometry sectors tensorators hT A
    (identityAlong boundaryOps h))
  exact forall_congr' fun x => extendedPost_identity_iff symmetricLaws sectors h x _

end Wormholes.TracePairingData.CBU
