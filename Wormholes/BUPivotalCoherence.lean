module

public import Wormholes.BUPivotalIsos
public import Wormholes.BUFiniteTwistBar

/-!
# Coherence and unitarity of the two pivotal structures on 𝒞_BU^fd

The conjugate of each comparison is its component at the conjugate
object. Each inverse is the Hilbert adjoint. The proof uses the geometric
coherence equation and the compatibility of parity with conjugation.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 24000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y : CBUfd.{w} cylinders partitionFunction traceFolds}

open MonoidalCategory

attribute [local irreducible] tensorMap dagger tensor barObject CBU.instCategory


attribute [local irreducible] SectorResolution.rightPairing SectorResolution.leftPairing
  SectorResolution.resolvedCoev SectorResolution.resolvedEvAdjoint barMap


local notation "Bᶠ" => finiteOrderedBar symmetricLaws boundaryGeometry

theorem daggerPivotal_coherent (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (Bᶠ).map (daggerPivotal symmetricLaws boundaryGeometry X).hom =
      (daggerPivotal symmetricLaws boundaryGeometry (finiteBar symmetricLaws boundaryGeometry X)).hom := by
  exact ObjectProperty.hom_ext _ ((finiteOrderedBar_map symmetricLaws boundaryGeometry _).trans
    ((congrArg (barMap symmetricLaws boundaryGeometry.unitorLaws) (daggerPivotal_geometric symmetricLaws
      boundaryGeometry X)).trans
      ((geometricBarSquare_coherent symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry X.obj).trans
        (daggerPivotal_geometric symmetricLaws boundaryGeometry (finiteBar symmetricLaws boundaryGeometry
          X)).symm)))

theorem finiteTwistIso_coherent (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (Bᶠ).map ((finiteTwistIso symmetricLaws boundaryGeometry).hom.app X) =
      (finiteTwistIso symmetricLaws boundaryGeometry).hom.app (finiteBar symmetricLaws boundaryGeometry X) := by
  exact ObjectProperty.hom_ext _ ((finiteOrderedBar_map symmetricLaws boundaryGeometry _).trans
    ((congrArg (barMap symmetricLaws boundaryGeometry.unitorLaws)
      (finiteTwistIso_hom symmetricLaws boundaryGeometry X)).trans
      ((finiteTwist_bar symmetricLaws boundaryGeometry X.property).trans
        (finiteTwistIso_hom symmetricLaws boundaryGeometry (finiteBar symmetricLaws boundaryGeometry X)).symm)))

theorem daggerPivotal_unitary (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (daggerPivotal symmetricLaws boundaryGeometry X).inv = finiteDagger (daggerPivotal symmetricLaws
      boundaryGeometry X).hom :=
  ObjectProperty.hom_ext _ ((daggerPivotal_inv symmetricLaws boundaryGeometry X).trans
    (congrArg dagger (daggerPivotal_geometric symmetricLaws boundaryGeometry X)).symm)

/-- j_sym(X) = j_†(X) ∘ θ_X. Lean writes the successive isomorphisms in diagrammatic order. -/
theorem symmetricPivotal_factor (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    symmetricPivotal symmetricLaws boundaryGeometry X = (finiteTwistIso symmetricLaws boundaryGeometry).app
      X ≪≫ daggerPivotal symmetricLaws boundaryGeometry X :=
  (symmetricPivotalIso_app symmetricLaws boundaryGeometry X).symm

theorem symmetricPivotal_coherent (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (Bᶠ).map (symmetricPivotal symmetricLaws boundaryGeometry X).hom =
      (symmetricPivotal symmetricLaws boundaryGeometry (finiteBar symmetricLaws boundaryGeometry X)).hom := by
  rw [symmetricPivotal_factor, symmetricPivotal_factor,
    Iso.trans_hom, Iso.trans_hom, Functor.map_comp]
  exact congrArg₂ (fun f g => f ≫ g) (finiteTwistIso_coherent symmetricLaws boundaryGeometry X)
    (daggerPivotal_coherent symmetricLaws boundaryGeometry X)

theorem symmetricPivotal_unitary (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (symmetricPivotal symmetricLaws boundaryGeometry X).inv = finiteDagger (symmetricPivotal symmetricLaws
      boundaryGeometry X).hom := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  rw [symmetricPivotal_factor, Iso.trans_inv, Iso.trans_hom,
    (finiteMonoidalDagger symmetricLaws boundaryGeometry).comp]
  exact congrArg₂ (fun f g => f ≫ g) (daggerPivotal_unitary symmetricLaws boundaryGeometry X)
    (finiteTwistIso_unitary symmetricLaws boundaryGeometry X)

end Wormholes.TracePairingData.CBU
