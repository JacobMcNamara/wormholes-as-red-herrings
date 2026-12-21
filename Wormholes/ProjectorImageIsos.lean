module

public import Wormholes.KetNaturality
public import Wormholes.BoundaryRestriction
public import Wormholes.ImageTensor
public import Wormholes.SectorDimension

/-!
# Symmetry and associativity on images of Hilbert–Schmidt projectors

Let X = im(P) with P ∈ 𝒜_B. If P is Hilbert–Schmidt, it is represented
by a vector in ℋ_{B ⊔ B̄}, via (7.29) and the left regular representation.
We use these vectors to restrict the symmetry, associator and unitors
of disjoint union to the corresponding images. Minimal projectors
are Hilbert–Schmidt by the trace inequality and the construction
of minimal projectors in §7.3.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory

namespace ProjectorImage
variable (X : ProjectorImage bordisms partitionFunction traceFolds)

/-- The Hilbert–Schmidt morphism representing P and the equation
that it acts by P in the left regular representation. The representation
is faithful. The choice of vector therefore carries no further data. -/
structure HSProjector where
  ket : bordisms.HSHom partitionFunction X.obj X.obj
  eq : regularL partitionFunction traceFolds ket = X.projector

/-- A minimal projector defines a Hilbert–Schmidt morphism. -/
def hsProjector (cylinders : bordisms.CylinderSemigroup) (h : X.IsMinimal) : X.HSProjector :=
  ⟨(minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders h).choose,
    (minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders h).choose_spec⟩

/-- The identity on the Hartle–Hawking object ∅ is represented by |∅⟩. -/
def emptyHSProjector (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    (spatial : bordisms.SpatialData) :
    (identityProjector partitionFunction traceFolds spatial.empty).HSProjector := by
  refine ⟨spatial.emptyKet partitionFunction, ?_⟩
  funext A
  apply ContinuousLinearMap.ext
  exact spatial.unit_left partitionFunction traceFolds

end ProjectorImage

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)

abbrev prod (X Y : ProjectorImage bordisms partitionFunction traceFolds) :=
  symmetricLaws.ketBoundaryIsos.partialComposition.tensorObj partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing X Y

def prodHSProjector (x : X.HSProjector) (y : Y.HSProjector) : (symmetricLaws.prod X Y).HSProjector :=
  ⟨disjointUnion.tensor partitionFunction _ _ _ _ x.ket y.ket,
    symmetricLaws.ketBoundaryIsos.partialComposition.product_represented partitionFunction traceFolds
      symmetricLaws.coherent.gluing _ _ x.eq y.eq⟩

def swapIso (x : X.HSProjector) (y : Y.HSProjector) : symmetricLaws.prod X Y ≅ symmetricLaws.prod Y X :=
  symmetricLaws.ketBoundaryIsos.restrictPostIsoOfRegular partitionFunction symmetricLaws.glue traceFolds _ _
    (boundaryOps.swap X.obj Y.obj)
    _ _ (symmetricLaws.prodHSProjector x y).eq (symmetricLaws.prodHSProjector y x).eq
    (fun _ z => KetBoundaryIsos.swap_compose partitionFunction traceFolds symmetricLaws.coherent x.ket y.ket z)

def assocIso (x : X.HSProjector) (y : Y.HSProjector) (v : V.HSProjector) : symmetricLaws.prod
    (symmetricLaws.prod X Y) V ≅ symmetricLaws.prod X (symmetricLaws.prod Y V) :=
  symmetricLaws.ketBoundaryIsos.restrictPostIsoOfRegular partitionFunction symmetricLaws.glue traceFolds _ _
    (boundaryOps.assoc X.obj Y.obj V.obj)
    _ _ (symmetricLaws.prodHSProjector (symmetricLaws.prodHSProjector x y) v).eq (symmetricLaws.prodHSProjector
      x (symmetricLaws.prodHSProjector y v)).eq
    (fun _ z => KetBoundaryIsos.assoc_compose partitionFunction traceFolds symmetricLaws.coherent x.ket y.ket
      v.ket z)

theorem swapIso_unitary :
    (symmetricLaws.swapIso x y).inv = imageDagger partitionFunction traceFolds (symmetricLaws.swapIso x
      y).hom := rfl

theorem assocIso_unitary :
    (symmetricLaws.assocIso x y v).inv = imageDagger partitionFunction traceFolds (symmetricLaws.assocIso x
      y v).hom := rfl

variable (unitorLaws : boundaryOps.UnitorLaws)

def unitLIso (x : X.HSProjector) (unitorLaws : boundaryOps.UnitorLaws) : X ≅ symmetricLaws.prod
    (identityProjector partitionFunction traceFolds spatial.empty) X :=
  symmetricLaws.ketBoundaryIsos.restrictPostIsoOfRegular partitionFunction symmetricLaws.glue traceFolds _ _
    (boundaryOps.unitL X.obj)
    _ _ x.eq (symmetricLaws.prodHSProjector (ProjectorImage.emptyHSProjector partitionFunction traceFolds
      spatial) x).eq
    (fun _ z => symmetricLaws.ketBoundaryIsos.unitL_compose partitionFunction traceFolds unitorLaws x.ket z)

theorem unitLIso_unitary :
    (symmetricLaws.unitLIso x unitorLaws).inv = imageDagger partitionFunction traceFolds
      (symmetricLaws.unitLIso x unitorLaws).hom := rfl

def unitRIso (x : X.HSProjector) (unitorLaws : boundaryOps.UnitorLaws) : X ≅ symmetricLaws.prod X
    (identityProjector partitionFunction traceFolds spatial.empty) :=
  symmetricLaws.ketBoundaryIsos.restrictPostIsoOfRegular partitionFunction symmetricLaws.glue traceFolds _ _
    (boundaryOps.unitR X.obj)
    _ _ x.eq (symmetricLaws.prodHSProjector x (ProjectorImage.emptyHSProjector partitionFunction traceFolds
      spatial)).eq
    (fun _ z => symmetricLaws.ketBoundaryIsos.unitR_compose partitionFunction traceFolds unitorLaws x.ket z)

theorem unitRIso_unitary :
    (symmetricLaws.unitRIso x unitorLaws).inv = imageDagger partitionFunction traceFolds
      (symmetricLaws.unitRIso x unitorLaws).hom := rfl

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
