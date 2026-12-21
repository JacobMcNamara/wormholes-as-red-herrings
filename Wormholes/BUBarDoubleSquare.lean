module

public import Wormholes.BUBarDoubleFunctor
public import Wormholes.BUBarCoherence

/-!
# The square of conjugation in the regular double commutant

The given double identification is natural for every bounded geometric
arrow. The third-conjugation coherence follows from its action on
conjugated auxiliary boundaries and the boundary geometry.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
  {X Y : CBUvN bordisms partitionFunction traceFolds}

private theorem double_comp_apply {V : CBUvN bordisms partitionFunction traceFolds} (f : X ⟶ Y) (g : Y ⟶ V)
    (A : Obj) (x : bordisms.HSHom partitionFunction A X.obj) : (f ≫ g).val A x = g.val A (f.val A x) := rfl

theorem barCBUvNIso_apply (X : CBUvN bordisms partitionFunction traceFolds) (A : Obj)
    (x : bordisms.HSHom partitionFunction A X.obj) :
    (barCBUvNIso symmetricLaws unitorLaws partitionFunction traceFolds X).hom.val A x =
      symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.double X.obj) x := rfl

/-- Naturality for the actual double identification on each geometric boundary. -/
theorem barCBUvNIso_natural (f : X ⟶ Y) :
    f ≫ (barCBUvNIso symmetricLaws unitorLaws partitionFunction traceFolds Y).hom =
      (barCBUvNIso symmetricLaws unitorLaws partitionFunction traceFolds X).hom ≫
        (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map ((barVnFunctor symmetricLaws
          unitorLaws partitionFunction traceFolds).map f) := by
  apply Subtype.ext
  funext A
  apply ContinuousLinearMap.ext
  intro x
  have h : symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.double Y.obj) (f.val A x) =
      (conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (conjugateVn symmetricLaws unitorLaws
        partitionFunction traceFolds (A := X.obj) (B := Y.obj) f)).val A
        (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.double X.obj) x) := by
    rw [← auxiliaryConjugation_overlap symmetricLaws unitorLaws partitionFunction
      traceFolds, ← auxiliaryConjugation_overlap symmetricLaws unitorLaws partitionFunction traceFolds,
      conjugateVn_aux, antiTransport_map, conjugateVn_apply]
  rw [double_comp_apply partitionFunction traceFolds, double_comp_apply partitionFunction traceFolds,
    barCBUvNIso_apply,
    barCBUvNIso_apply, barVnFunctor_map, barVnFunctor_map]
  simp only [barVnFunctor_obj]
  exact h

/-- The prescribed geometric unitary gives a natural comparison with the square. -/
def barSquareVn :
    𝟭 (CBUvN bordisms partitionFunction traceFolds) ≅ barVnFunctor symmetricLaws unitorLaws partitionFunction
      traceFolds ⋙ barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds :=
  NatIso.ofComponents (barCBUvNIso symmetricLaws unitorLaws partitionFunction traceFolds)
    (fun f => barCBUvNIso_natural symmetricLaws unitorLaws partitionFunction traceFolds f)

theorem barSquareVn_hom_app (X : CBUvN bordisms partitionFunction traceFolds) :
    (barSquareVn symmetricLaws unitorLaws partitionFunction traceFolds).hom.app X =
      (barCBUvNIso symmetricLaws unitorLaws partitionFunction traceFolds X).hom := rfl

theorem barSquareVn_unitary (X : CBUvN bordisms partitionFunction traceFolds) :
    (barSquareVn symmetricLaws unitorLaws partitionFunction traceFolds).inv.app X =
      vNDagger partitionFunction traceFolds ((barSquareVn symmetricLaws unitorLaws partitionFunction
      traceFolds).hom.app X) :=
  barCBUvNIso_unitary symmetricLaws unitorLaws partitionFunction traceFolds X

variable (boundaryGeometry : boundaryOps.BoundaryGeometry)

include boundaryGeometry in
/-- Conjugating a double identification gives the double identification
of the conjugate boundary. -/
theorem barCBUvNIso_coherent (X : CBUvN bordisms partitionFunction traceFolds) :
    (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map (barCBUvNIso symmetricLaws
      unitorLaws partitionFunction traceFolds X).hom =
      (barCBUvNIso symmetricLaws unitorLaws partitionFunction traceFolds ((barVnFunctor symmetricLaws
        unitorLaws partitionFunction traceFolds).obj X)).hom := by
  symm
  apply conjugateVn_unique symmetricLaws unitorLaws partitionFunction traceFolds
    (A := X.obj) (B := kets.bar (kets.bar X.obj)) (barCBUvNIso symmetricLaws unitorLaws partitionFunction
      traceFolds X).hom
  intro A x
  exact (hsConjugation_post_double symmetricLaws unitorLaws partitionFunction traceFolds boundaryGeometry A
    X.obj x).symm

end Wormholes.TracePairingData.CBU
