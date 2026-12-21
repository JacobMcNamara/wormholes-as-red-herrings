module

public import Wormholes.BUExtendedAntiunitary
public import Wormholes.BUDoubleConjugationEquiv

/-!
# Testing antiunitary naturality on regular arrows

Composing on the source side with a positive cylinder puts any
double-commutant arrow into the regular ideal. Naturality there suffices
by strong convergence to the identity.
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
  directSum𝒯 SectorRepresentatives.fiberOp extended𝒯 extendedUnitaryAtEmpty

local notation "𝒯̂" => extended𝒯 symmetricLaws boundaryGeometry sectors tensorators hT

local notation "j" => conjugateVn symmetricLaws boundaryGeometry.unitorLaws partitionFunction traceFolds
local notation "m[" U "," V "," g "]" => extendedMap sectors cylinders (embedding.map (X :=
  d[U]) (Y := d[V]) g)

variable {C : Obj}

theorem regularAfter (g : vNHom partitionFunction traceFolds A B) (u : bordisms.HSHom partitionFunction C A) :
    vNComp partitionFunction traceFolds (vNOfHS partitionFunction traceFolds u) g =
      vNOfHS partitionFunction traceFolds (g.val C u) :=
  Subtype.ext (multiplier_regularL_family partitionFunction traceFolds g.property u).symm

theorem extendedDouble_comp (f : vNHom partitionFunction traceFolds A B)
    (g : vNHom partitionFunction traceFolds B C)
    (x : 𝒵obj (embedding.{w}.obj d[A])) :
    m[A,C,vNComp partitionFunction traceFolds f g] x = m[B,C,g] (m[A,B,f] x) := by
  change 𝒵map (embedding.map (X := d[A]) (Y := d[C])
    ((show d[A] ⟶ d[B] from f) ≫ (show d[B] ⟶ d[C] from g))) x = _
  rw [CategoryTheory.Functor.map_comp, extendedMap_comp, ContinuousLinearMap.comp_apply]

theorem extended𝒯_double_of_regular
    (hr : ∀ u : bordisms.HSHom partitionFunction A B, ∀ x : 𝒵obj (embedding.{w}.obj d[A]),
      m[kets.bar A,kets.bar B,j (vNOfHS partitionFunction traceFolds u)] (𝒯̂ A x) =
      𝒯̂ B (m[A,B,vNOfHS partitionFunction traceFolds u] x))
    (f : vNHom partitionFunction traceFolds A B) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    m[kets.bar A,kets.bar B,j f] (𝒯̂ A x) = 𝒯̂ B (m[A,B,f] x) := by
  have hlim := extendedCylinder_strong sectors (cylinders := cylinders) A x
  have l := ((m[kets.bar A,kets.bar B,j f]).continuous.comp (𝒯̂ A).continuous).continuousAt.tendsto.comp hlim
  have r := ((𝒯̂ B).continuous.comp (m[A,B,f]).continuous).continuousAt.tendsto.comp hlim
  refine tendsto_nhds_unique_of_eventuallyEq l r (Filter.Eventually.of_forall fun t => ?_)
  let u := bordisms.ket partitionFunction (cylinders.cyl A t)
  have ht : m[kets.bar A,kets.bar A,j (vNOfHS partitionFunction traceFolds u)] (𝒯̂ A x) =
      𝒯̂ A (m[A,A,vNOfHS partitionFunction traceFolds u] x) := by
    rw [conjugateVn_ket]
    exact extended𝒯_natural symmetricLaws boundaryGeometry sectors tensorators hT (cylinders.cyl A t) x
  change m[kets.bar A,kets.bar B,j f] (𝒯̂ A (m[A,A,vNOfHS partitionFunction traceFolds u] x)) =
    𝒯̂ B (m[A,B,f] (m[A,A,vNOfHS partitionFunction traceFolds u] x))
  have hc := hr (f.val A u) x
  rw [← regularAfter, conjugateVn_comp, extendedDouble_comp, extendedDouble_comp, ht] at hc
  exact hc

end Wormholes.TracePairingData.CBU
