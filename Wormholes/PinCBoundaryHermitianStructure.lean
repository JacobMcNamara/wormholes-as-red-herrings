module

public import Wormholes.PinCRhoOnCover
public import Wormholes.PinCCollarIsoDuality
public import Wormholes.SpatialBoundaryHermitianStructure

/-!
# Hermitian structures and twists for disjoint unions of Pinᶜ collars

The functor to covers detects both the permutation of the components
and the isomorphism on each one. It sends θ to the componentwise deck
transformation. The image of ρ is the componentwise lift of reflection,
with the orientation and unit normal both reversed in the target.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarWithReflections

open CategoryTheory Wormholes.Spatial Wormholes.Spatial.Germ
open Boundary (pointwise family)

universe r l u v m j a w

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

def inducedBoundaryMap (d : Axis L) :
    Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d) ⥤ Boundary.{w} (OrientedCoverWithNormal V) :=
  Boundary.map (toOrientedCover d)

instance inducedBoundaryMap_faithful (d : Axis L) :
    (inducedBoundaryMap.{r,l,u,v,m,j,a,w} (V := V) (b := b) d).Faithful := by
  unfold inducedBoundaryMap
  infer_instance

variable {d : Axis L} (A : Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d))

theorem inducedBoundaryMap_twist :
    (inducedBoundaryMap d).map (Boundary.twist (twistIso d) A) =
      Boundary.twist (OrientedCoverWithNormal.deckIso V) ((inducedBoundaryMap d).obj A) :=
  Boundary.map_twist (toOrientedCover d) (twistIso d) (OrientedCoverWithNormal.deckIso V)
    (fun X => Iso.ext (inducedCoverMap_twist X)) A

local notation "X" => fun i => underlyingCoverWithNormal (A.piece i)
local notation "Y" => fun i => underlyingCoverWithNormal (reversed (conjugate (A.piece i)))
local notation "Z" => fun i => OrientedCoverWithNormal.reversed (OrientedCoverWithNormal.conjugate (underlyingCoverWithNormal (A.piece i)))
local notation "hermitianStructures" => Boundary.rhoFamily (bar d) (reverseArrowOfTime d) (hermitianIso d) A

theorem inducedBoundaryMap_twist_pointwise :
    (inducedBoundaryMap d).map (Boundary.twist (twistIso d) A) =
      pointwise (X) (X) (fun i => (underlyingCoverWithNormal (A.piece i)).interchange) :=
  (inducedBoundaryMap_twist A).trans (Boundary.pointwise_twist (X) (OrientedCoverWithNormal.deckIso V)).symm

theorem inducedBoundaryMap_rho :
    (inducedBoundaryMap d).map (hermitianStructures) = pointwise (X) (Y) (fun i => inducedCoverReflection d (A.piece i).collar) :=
  (Boundary.map_pointwise (toOrientedCover d) A.piece (fun i => (A.piece i).conjugate.reversed)
    (fun i => hermitian (A.piece i))).trans
      ((Boundary.pointwise_eq_iff (X) (Y) _ _).mpr fun i => inducedCoverMap_rho (A.piece i))

theorem inducedBoundaryMap_labels :
    (inducedBoundaryMap d).obj ((Boundary.map (reverseArrowOfTime d)).obj ((Boundary.map (bar d)).obj A)) =
      (OrientedCoverWithNormal.boundaryReverseArrowOfTime V).obj
        ((OrientedCoverWithNormal.boundaryBar V).obj ((inducedBoundaryMap d).obj A)) :=
  congrArg family (funext fun i : A.Index =>
    Collar.coverWithNormal_conjugateDual d.vec d.unit d.rank (A.piece i).collar)

theorem inducedBoundaryMap_rho_reindex :
    (inducedBoundaryMap d).map (hermitianStructures) ≫ eqToHom (inducedBoundaryMap_labels A) =
      OrientedCoverWithNormal.familyHermitian (X)
        (fun i => Collar.rho d.vec d.unit d.rank (A.piece i).collar) := by
  let h := fun i => Collar.coverWithNormal_conjugateDual d.vec d.unit d.rank (A.piece i).collar
  have hr : (inducedBoundaryMap d).map (hermitianStructures) =
      pointwise (X) (Y) (fun i => inducedCoverMap (hermitian (A.piece i))) :=
    Boundary.map_pointwise (toOrientedCover d) A.piece (fun i => (A.piece i).conjugate.reversed)
      (fun i => hermitian (A.piece i))
  have he : (show family (Y) ⟶ family (Z) from pointwise (Y) (Z) (fun i => eqToHom (h i))) =
      eqToHom (inducedBoundaryMap_labels A) :=
    Boundary.pointwise_eqToHom (Y) (Z) h
  rw [hr, ← he]
  exact (Boundary.pointwise_trans (X) (Y) (Z) (fun i => inducedCoverMap (hermitian (A.piece i)))
    (fun i => eqToHom (h i))).trans
      ((Boundary.pointwise_eq_iff (X) (Z) _ _).mpr fun i => inducedRho_eq (A.piece i))

end Wormholes.PinPlus.PinC.CollarWithReflections
