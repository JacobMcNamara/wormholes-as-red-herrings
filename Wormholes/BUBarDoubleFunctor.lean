module

public import Wormholes.BUDoubleConjugationEquiv
public import Wormholes.BoundaryMultiplier
public import Mathlib.CategoryTheory.Equivalence

/-!
# Conjugation of spatial manifolds in 𝒞_BU^vN

On objects, B ↦ B̄. On morphisms, we conjugate the operators
of (7.23) by the antiunitaries on the two-boundary Hilbert spaces.
The resulting functor preserves the adjoint. It is fully faithful
by the inverse operation on these families and essentially
surjective by the identification B̄̄ ≅ B.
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

/-- Geometric conjugation extended to all bounded double-commutant arrows. -/
def barVnFunctor : CBUvN bordisms partitionFunction traceFolds ⥤ CBUvN bordisms partitionFunction
    traceFolds where
  obj X := ⟨kets.bar X.obj⟩
  map f := conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds f
  map_id X := by
    apply Subtype.ext
    funext A
    exact antiTransport_id (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds A X.obj)
  map_comp f g := conjugateVn_comp symmetricLaws unitorLaws partitionFunction traceFolds f g

theorem barVnFunctor_obj (X : CBUvN bordisms partitionFunction traceFolds) :
    (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).obj X = ⟨kets.bar X.obj⟩ := rfl

theorem barVnFunctor_map (f : X ⟶ Y) :
    (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map f =
      conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds f := rfl

theorem barVnFunctor_dagger (f : X ⟶ Y) :
    (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map (vNDagger partitionFunction
      traceFolds f) =
      vNDagger partitionFunction traceFolds ((barVnFunctor symmetricLaws unitorLaws partitionFunction
        traceFolds).map f) :=
  conjugateVn_adjoint symmetricLaws unitorLaws partitionFunction traceFolds f

theorem barVnFunctor_add (f g : X ⟶ Y) :
    (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map (f + g) =
      (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map f +
        (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map g :=
  map_add (conjugateVnEquiv symmetricLaws unitorLaws partitionFunction traceFolds X.obj Y.obj) f g

theorem barVnFunctor_smul (c : ℂ) (f : X ⟶ Y) :
    (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map (c • f) =
      star c • (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map f :=
  map_smulₛₗ (conjugateVnEquiv symmetricLaws unitorLaws partitionFunction traceFolds X.obj Y.obj) c f

/-- The inverse on hom spaces is the explicit pullback of auxiliary operators. -/
def barVnFullyFaithful : (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).FullyFaithful where
  preimage {X Y} f := unconjugateVn symmetricLaws unitorLaws partitionFunction traceFolds X.obj Y.obj f
  map_preimage {X Y} f :=
    conjugateVn_unconjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (A := X.obj) (B := Y.obj) f
  preimage_map f := unconjugateVn_conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds f

/-- The given identification of a boundary with its double conjugate,
viewed as an isomorphism in the double commutant. -/
def barCBUvNIso (X : CBUvN bordisms partitionFunction traceFolds) :
    X ≅ (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).obj ((barVnFunctor symmetricLaws
      unitorLaws partitionFunction traceFolds).obj X) :=
  symmetricLaws.ketBoundaryIsos.postIso partitionFunction symmetricLaws.glue traceFolds (boundaryOps.double
    X.obj)

theorem barCBUvNIso_unitary (X : CBUvN bordisms partitionFunction traceFolds) :
    (barCBUvNIso symmetricLaws unitorLaws partitionFunction traceFolds X).inv =
      vNDagger partitionFunction traceFolds (barCBUvNIso symmetricLaws unitorLaws partitionFunction traceFolds
      X).hom :=
  symmetricLaws.ketBoundaryIsos.postIso_unitary partitionFunction symmetricLaws.glue traceFolds
    (boundaryOps.double X.obj)

theorem barVnFunctor_essSurj : (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).EssSurj where
  mem_essImage X :=
    ⟨(barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).obj X,
      ⟨(barCBUvNIso symmetricLaws unitorLaws partitionFunction traceFolds X).symm⟩⟩

instance barVnFunctor_isEquivalence : (barVnFunctor symmetricLaws unitorLaws partitionFunction
    traceFolds).IsEquivalence where
  faithful := (barVnFullyFaithful symmetricLaws unitorLaws partitionFunction traceFolds).faithful
  full := (barVnFullyFaithful symmetricLaws unitorLaws partitionFunction traceFolds).full
  essSurj := barVnFunctor_essSurj symmetricLaws unitorLaws partitionFunction traceFolds

end Wormholes.TracePairingData.CBU
