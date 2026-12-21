module

public import Wormholes.BUBarSumSquare
public import Wormholes.BUBarFunctor

/-!
# The double comparison in the baby universe category

Naturality on Hilbert sums identifies the transported support projection
with its double conjugate. Restricting the geometric unitary to these
supports gives a natural isomorphism from the identity functor to the
square of conjugation. Compatibility with conjugation descends separately.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (h : ∀ (A B : Obj) (x : bordisms.HSHom partitionFunction A B),
    auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds A (kets.bar B)
      (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A B x) =
      symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.double B) x)
  {X Y : CBU.{w} bordisms partitionFunction traceFolds}

/-- Restrict the double identification to the source and target supports. -/
def barUnitary (X : CBU.{w} bordisms partitionFunction traceFolds) : X ⟶ barObject symmetricLaws unitorLaws
    (barObject symmetricLaws unitorLaws X) := by
  let v := X.projector ≫ barSumUnitary symmetricLaws X.ambient
  have hl : X.projector ≫ v = v := by unfold v; rw [← Category.assoc, X.idempotent]
  have hr : v ≫ barSumMap symmetricLaws unitorLaws (barSumMap symmetricLaws unitorLaws X.projector) = v := by
    unfold v
    rw [Category.assoc, ← barSumUnitary_natural symmetricLaws unitorLaws h X.projector, ← Category.assoc,
      X.idempotent]
  exact ⟨v, hl, hr⟩

theorem barUnitary_val (X : CBU.{w} bordisms partitionFunction traceFolds) :
    (barUnitary symmetricLaws unitorLaws h X).val = X.projector ≫ barSumUnitary symmetricLaws X.ambient := rfl

@[simp] theorem barUnitary_dagger (X : CBU.{w} bordisms partitionFunction traceFolds) :
    barUnitary symmetricLaws unitorLaws h X ≫ dagger (barUnitary symmetricLaws unitorLaws h X) = 𝟙 X := by
  apply hom_ext
  change (X.projector ≫ barSumUnitary symmetricLaws X.ambient) ≫ BUSum.dagger (X.projector ≫
    barSumUnitary symmetricLaws X.ambient) = X.projector
  rw [BUSum.dagger_comp, X.self, Category.assoc,
    ← Category.assoc (barSumUnitary symmetricLaws X.ambient), barSumUnitary_dagger, Category.id_comp,
    X.idempotent]

@[simp] theorem dagger_barUnitary (X : CBU.{w} bordisms partitionFunction traceFolds) :
    dagger (barUnitary symmetricLaws unitorLaws h X) ≫ barUnitary symmetricLaws unitorLaws h X =
      𝟙 (barObject symmetricLaws unitorLaws (barObject symmetricLaws unitorLaws X)) := by
  apply hom_ext
  change BUSum.dagger (X.projector ≫ barSumUnitary symmetricLaws X.ambient) ≫ X.projector ≫
    barSumUnitary symmetricLaws X.ambient =
    barSumMap symmetricLaws unitorLaws (barSumMap symmetricLaws unitorLaws X.projector)
  rw [BUSum.dagger_comp, X.self, Category.assoc,
    ← Category.assoc X.projector, X.idempotent, barSumUnitary_natural symmetricLaws unitorLaws h X.projector,
    ← Category.assoc, dagger_barSumUnitary, Category.id_comp]

theorem barUnitary_natural (f : X ⟶ Y) :
    f ≫ barUnitary symmetricLaws unitorLaws h Y = barUnitary symmetricLaws unitorLaws h X ≫
      barMap symmetricLaws unitorLaws (barMap symmetricLaws unitorLaws f) := by
  apply hom_ext
  change f.val ≫ Y.projector ≫ barSumUnitary symmetricLaws Y.ambient =
    (X.projector ≫ barSumUnitary symmetricLaws X.ambient) ≫ barSumMap symmetricLaws unitorLaws
      (barSumMap symmetricLaws unitorLaws f.val)
  rw [← Category.assoc, target_support, Category.assoc, ← barSumUnitary_natural symmetricLaws unitorLaws h f.val,
    ← Category.assoc, source_support]

theorem barUnitary_coherent
    (k : ∀ (A B : Obj) (x : bordisms.HSHom partitionFunction A B),
      hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A (kets.bar (kets.bar B))
        (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.double B) x) =
        symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (kets.bar A)
          (boundaryOps.double (kets.bar B)) (hsConjugation symmetricLaws unitorLaws partitionFunction
          traceFolds A B x))
    (X : CBU.{w} bordisms partitionFunction traceFolds) :
    barMap symmetricLaws unitorLaws (barUnitary symmetricLaws unitorLaws h X) =
      barUnitary symmetricLaws unitorLaws h (barObject symmetricLaws unitorLaws X) := by
  apply hom_ext
  change barSumMap symmetricLaws unitorLaws (X.projector ≫ barSumUnitary symmetricLaws X.ambient) =
    barSumMap symmetricLaws unitorLaws X.projector ≫ barSumUnitary symmetricLaws (barSum kets X.ambient)
  rw [barSumMap_comp, barSumUnitary_coherent symmetricLaws unitorLaws k]

/-- The inverse of the comparison is its categorical dagger. -/
def barUnitaryIso (X : CBU.{w} bordisms partitionFunction traceFolds) : X ≅ barObject symmetricLaws unitorLaws
    (barObject symmetricLaws unitorLaws X) where
  hom := barUnitary symmetricLaws unitorLaws h X
  inv := dagger (barUnitary symmetricLaws unitorLaws h X)
  hom_inv_id := barUnitary_dagger symmetricLaws unitorLaws h X
  inv_hom_id := dagger_barUnitary symmetricLaws unitorLaws h X

set_option maxHeartbeats 800000

/-- The geometric comparison on the completed category. -/
def barSquareIso :
    𝟭 (CBU.{w} bordisms partitionFunction traceFolds) ≅ barFunctor symmetricLaws unitorLaws ⋙ barFunctor
      symmetricLaws unitorLaws :=
  NatIso.ofComponents (barUnitaryIso symmetricLaws unitorLaws h) (by
    intro X Y f
    dsimp only [Functor.id_map, Functor.comp_map, barFunctor, barUnitaryIso]
    exact barUnitary_natural symmetricLaws unitorLaws h f)

@[simp] theorem barSquareIso_hom_app (X : CBU.{w} bordisms partitionFunction traceFolds) :
    (barSquareIso.{w} symmetricLaws unitorLaws h).hom.app X = barUnitary symmetricLaws unitorLaws h X := rfl

@[simp] theorem barSquareIso_inv_app (X : CBU.{w} bordisms partitionFunction traceFolds) :
    (barSquareIso.{w} symmetricLaws unitorLaws h).inv.app X = dagger (barUnitary symmetricLaws unitorLaws h
      X) := rfl

end Wormholes.TracePairingData.CBU
