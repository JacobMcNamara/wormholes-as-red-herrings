module

public import Wormholes.BUExtendedAntiunitaryTest
public import Wormholes.BURegularAction

/-!
# Canonical conjugation intertwines the whole double commutant

The geometric identity on bordisms extends first to the Hilbert space
of arrows by ket density. Positive cylinders then test arbitrary bounded
double-commutant morphisms.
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

local notation "𝒵obj" => extendedSpace sectors cylinders
local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "ι[" X "]" => embedding.obj d[X]
local notation "b[" f "]" => embedding.map (vNOfBordism partitionFunction traceFolds f)

attribute [local irreducible] embedding extendedMap extendedBoundary
  directSum𝒯 SectorRepresentatives.fiberOp extended𝒯 extendedUnitaryAtEmpty

local notation "𝒯̂" => extended𝒯 symmetricLaws boundaryGeometry sectors tensorators hT

local notation "j" => conjugateVn symmetricLaws boundaryGeometry.unitorLaws partitionFunction traceFolds
local notation "m[" U "," V "," g "]" => extendedMap sectors cylinders (embedding.map (X :=
  d[U]) (Y := d[V]) g)

local notation "k" => hsConjugation symmetricLaws boundaryGeometry.unitorLaws partitionFunction traceFolds

attribute [local irreducible] regularAction hsConjugation

theorem extended𝒯_regularAction (u : bordisms.HSHom partitionFunction A B) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    regularAction sectors cylinders (A := kets.bar A) (B := kets.bar B) (𝒯̂ A x) (k A B u) =
      𝒯̂ B (regularAction sectors cylinders (A := A) (B := B) x u) := by
  induction u using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smulₛₗ, RingHom.id_apply, ha]
  | hket f =>
    change regularAction sectors cylinders (B := kets.bar B) (𝒯̂ A x)
      (k A B (bordisms.ket partitionFunction f)) =
      𝒯̂ B (regularAction sectors cylinders (B := B) x (bordisms.ket partitionFunction f))
    simp only [hsConjugation_ket, regularAction_apply]
    exact extended𝒯_natural symmetricLaws boundaryGeometry sectors tensorators hT f x

theorem extended𝒯_double (f : vNHom partitionFunction traceFolds A B) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    m[kets.bar A,kets.bar B,j f] (𝒯̂ A x) = 𝒯̂ B (m[A,B,f] x) := by
  refine extended𝒯_double_of_regular symmetricLaws boundaryGeometry sectors tensorators hT ?_ f x
  intro u y
  rw [conjugateVn_regular]
  have hr := extended𝒯_regularAction symmetricLaws boundaryGeometry sectors tensorators hT u y
  simp only [regularAction_apply] at hr
  exact hr

end Wormholes.TracePairingData.CBU
