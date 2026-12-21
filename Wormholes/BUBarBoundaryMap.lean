module

public import Wormholes.BUBarTwiceBoundary
public import Wormholes.BUBarSector

/-!
# Conjugating an embedded boundary map

The equality of the two identity supports defines a unitary natural
comparison for all double-commutant arrows. Its composite with its
conjugate is exactly the target identification used in both pivotal formulas.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

local notation "d[" A "]" => (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws

private theorem transport_square {X Y X' Y' : CBU.{w} bordisms partitionFunction traceFolds}
    (hx : X = X') (hy : Y = Y') (f : X ⟶ Y) (g : X' ⟶ Y') (h : HEq f g) :
    f ≫ (eqToIso hy).hom = (eqToIso hx).hom ≫ g := by
  subst X' Y'
  simpa using eq_of_heq h

private theorem boundary_transport_unitary {X Y : CBU.{w} bordisms partitionFunction traceFolds} (h : X = Y) :
    (eqToIso h).inv = dagger (eqToIso h).hom := by
  subst Y
  simp

theorem barObject_embedding_unitary (A : Obj) :
    (eqToIso (barObject_embedding.{w} symmetricLaws boundaryGeometry partitionFunction traceFolds A)).inv =
      dagger (eqToIso (barObject_embedding symmetricLaws boundaryGeometry partitionFunction traceFolds A)).hom :=
  boundary_transport_unitary partitionFunction traceFolds (barObject_embedding symmetricLaws boundaryGeometry
    partitionFunction traceFolds A)

attribute [local irreducible] BUSum.instCategory

theorem barObject_embedding_natural {A B : Obj} (f : vNHom partitionFunction traceFolds A B) :
    barMap symmetricLaws boundaryGeometry.unitorLaws (embedding.{w}.map (X := d[A]) (Y := d[B]) f) ≫
      (eqToIso (barObject_embedding symmetricLaws boundaryGeometry partitionFunction traceFolds B)).hom =
    (eqToIso (barObject_embedding symmetricLaws boundaryGeometry partitionFunction traceFolds A)).hom ≫
      embedding.map (X := d[kets.bar A]) (Y := d[kets.bar B])
        (conjugateVn symmetricLaws boundaryGeometry.unitorLaws partitionFunction traceFolds f) := by
  refine transport_square partitionFunction traceFolds (barObject_embedding.{w} symmetricLaws boundaryGeometry
    partitionFunction traceFolds A)
    (barObject_embedding symmetricLaws boundaryGeometry partitionFunction traceFolds B) _ _ ?_
  refine heq_of_val_heq (barObject_embedding symmetricLaws boundaryGeometry partitionFunction traceFolds A)
    (barObject_embedding symmetricLaws boundaryGeometry partitionFunction traceFolds B) _ _ (heq_of_eq ?_)
  exact barSumMap_amplify.{w} symmetricLaws boundaryGeometry.unitorLaws (A := d[A]) (B := d[B]) f

private theorem bar_transport_comp {X Y V : CBU.{w} bordisms partitionFunction traceFolds} (h : X = Y)
    (k : conjugateObj Y = V) :
    barMap symmetricLaws boundaryGeometry.unitorLaws (eqToIso h).hom ≫ (eqToIso k).hom =
      (eqToIso ((congrArg (barObject symmetricLaws boundaryGeometry.unitorLaws) h).trans k)).hom := by
  subst Y V
  simp only [eqToIso_refl, Iso.refl_hom, barMap_id, Category.id_comp]

theorem barObject_embedding_twice (A : Obj) :
    barMap symmetricLaws boundaryGeometry.unitorLaws (eqToIso (barObject_embedding.{w} symmetricLaws
      boundaryGeometry partitionFunction traceFolds A)).hom ≫
      (eqToIso (barObject_embedding symmetricLaws boundaryGeometry partitionFunction traceFolds
        (kets.bar A))).hom =
      (barTwiceEmbeddingIso symmetricLaws boundaryGeometry partitionFunction traceFolds A).hom :=
  bar_transport_comp symmetricLaws boundaryGeometry partitionFunction traceFolds (barObject_embedding
    symmetricLaws boundaryGeometry partitionFunction traceFolds A)
    (barObject_embedding symmetricLaws boundaryGeometry partitionFunction traceFolds (kets.bar A))

end Wormholes.TracePairingData.CBU
