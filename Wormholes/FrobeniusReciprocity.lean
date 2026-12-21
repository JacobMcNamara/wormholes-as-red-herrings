module

public import Wormholes.CompressionEquiv
public import Wormholes.CompletedPartialDuality
public import Wormholes.ProjectorImageDual

/-!
# Frobenius reciprocity in 𝒞_BU^fd (§8.2)

Here X, Y and V are images of projectors represented by
Hilbert–Schmidt morphisms. By (8.9), the dual of V is V̄.
The unitary identification

    Hom(X, Y ⊔ V) ≃ Hom(X ⊔ V̄, Y)

is the restriction of the one for Hilbert–Schmidt morphisms.
We prove that it commutes with compression by the projectors.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)

theorem dualizeRightOutput_compression (a : bordisms.HSHom partitionFunction X.obj (symmetricLaws.prod Y
    V).obj) :
    symmetricLaws.dualizeRightOutputUnitary partitionFunction X.obj Y.obj V.obj
        (x.compression (symmetricLaws.prodHSProjector y v) a) =
      (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)).compression y
        (symmetricLaws.dualizeRightOutputUnitary partitionFunction X.obj Y.obj V.obj a) :=
  symmetricLaws.dualizeRightOutput_comp traceFolds y.ket v.ket x.ket a

def dualizeRightOutputEquiv : (X ⟶ symmetricLaws.prod Y V) ≃ₗ[ℂ] (symmetricLaws.prod X (symmetricLaws.dualObj
    v) ⟶ Y) :=
  x.carryEquiv (symmetricLaws.prodHSProjector y v) cylinders (symmetricLaws.prodHSProjector x
    (symmetricLaws.dualHSProjector v)) y
    (symmetricLaws.dualizeRightOutputUnitary partitionFunction X.obj Y.obj V.obj)
      (symmetricLaws.dualizeRightOutput_compression x y v)

theorem dualizeRightOutputEquiv_ket (f : X ⟶ symmetricLaws.prod Y V) :
    (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)).outKet
      (symmetricLaws.dualizeRightOutputEquiv x y v f) =
      symmetricLaws.dualizeRightOutputUnitary partitionFunction X.obj Y.obj V.obj (x.outKet f) :=
  x.outKet_carryEquiv (symmetricLaws.prodHSProjector y v) cylinders (symmetricLaws.prodHSProjector x
    (symmetricLaws.dualHSProjector v)) y
    (symmetricLaws.dualizeRightOutputUnitary partitionFunction X.obj Y.obj V.obj)
      (symmetricLaws.dualizeRightOutput_compression x y v) f

theorem dualizeRightOutputEquiv_inner (f g : X ⟶ symmetricLaws.prod Y V) :
    inner ℂ ((symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)).outKet
      (symmetricLaws.dualizeRightOutputEquiv x y v f))
      ((symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)).outKet
        (symmetricLaws.dualizeRightOutputEquiv x y v g)) =
      inner ℂ (x.outKet f) (x.outKet g) :=
  x.carryEquiv_inner (symmetricLaws.prodHSProjector y v) cylinders (symmetricLaws.prodHSProjector x
    (symmetricLaws.dualHSProjector v)) y
    (symmetricLaws.dualizeRightOutputUnitary partitionFunction X.obj Y.obj V.obj)
      (symmetricLaws.dualizeRightOutput_compression x y v) f g

include x y in
theorem dualizeRightOutputEquiv_finrank :
    Module.finrank ℂ (X ⟶ symmetricLaws.prod Y V) = Module.finrank ℂ (symmetricLaws.prod X
      (symmetricLaws.dualObj v) ⟶ Y) :=
  (symmetricLaws.dualizeRightOutputEquiv x y v).finrank_eq

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
