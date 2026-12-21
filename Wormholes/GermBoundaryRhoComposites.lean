module

public import Wormholes.SpatialBoundaryPointwise
public import Wormholes.GermBoundaryReversal
public import Wormholes.GermCoverHermitianStructure

/-!
# Composites of Hermitian structures on a disjoint union

In this example we work with an oriented double cover and a choice
of normal. After identifying (X^∨)^∨ with X, compute the composites
in the Pin⁺ convention component by component. The identification
with the double conjugate uses `boundaryDoubleConjugation`.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.OrientedCoverWithNormal

open CategoryTheory
open Boundary (family pointwise)

universe w u v

variable {I : Type w} [Finite I] {V : Type*}

local notation "conjugateBoundary" => boundaryBar V

def boundaryDoubleConjugation (A : Boundary.{w} (OrientedCoverWithNormal.{u,v} V)) :
    A ⟶ (conjugateBoundary).obj ((conjugateBoundary).obj A) :=
  eqToHom (Functor.congr_obj (boundaryBar_involutive V) A).symm

variable [AddCommGroup V]

local notation "D" => boundaryReverseArrowOfTime V

def boundaryComparison (A : Boundary.{w} (OrientedCoverWithNormal.{u,v} V))
    (f : A ⟶ (D).obj ((conjugateBoundary).obj A))
    (g : (D).obj ((conjugateBoundary).obj A) ⟶ (D).obj ((D).obj ((conjugateBoundary).obj ((conjugateBoundary).obj A)))) :
    A ⟶ (conjugateBoundary).obj ((conjugateBoundary).obj A) :=
  f ≫ g ≫ eqToHom (Functor.congr_obj (boundaryReverseArrowOfTime_involutive V) ((conjugateBoundary).obj ((conjugateBoundary).obj A)))

variable (X : I → OrientedCoverWithNormal.{u,v} V) (f : ∀ i, Hermitian (X i))
  (g : ∀ i, Hermitian (X i).conjugate) (k : ∀ i, Hermitian (X i).conjugate.reversed)

local notation "Y" => (fun i => reversed (conjugate (X i)))
local notation "Z" => (fun i => conjugate (conjugate (X i)))
local notation "R" => (fun i => reversed (reversed (conjugate (conjugate (X i)))))

def familyHermitian : family X ⟶ (D).obj ((conjugateBoundary).obj (family X)) :=
  pointwise X (Y) f

omit [AddCommGroup V] in
theorem pointwise_doubleConjugation :
    pointwise X (Z) (fun i => (X i).doubleConjugation) = boundaryDoubleConjugation (family X) :=
  Boundary.pointwise_eqToHom X (Z) (fun i => (X i).conjugate_twice.symm)

theorem boundaryComparison_pointwise
    (l : ∀ i, (X i).conjugate.reversed ⟶ (X i).conjugate.conjugate.reversed.reversed) :
    boundaryComparison (family X) (familyHermitian X f) (pointwise (Y) (R) l) =
      pointwise X (Z) (fun i => comparison (f i) (l i)) := by
  let h := fun i => (X i).conjugate.conjugate.reversed_twice
  have he : (show family (R) ⟶ family (Z) from pointwise (R) (Z) (fun i => eqToHom (h i))) =
      eqToHom (Functor.congr_obj (boundaryReverseArrowOfTime_involutive V) ((conjugateBoundary).obj ((conjugateBoundary).obj (family X)))) :=
    Boundary.pointwise_eqToHom (R) (Z) h
  unfold boundaryComparison
  rw [← he]
  exact (congrArg (fun m : family (Y) ⟶ family (Z) => familyHermitian X f ≫ m)
    (Boundary.pointwise_trans (Y) (R) (Z) l (fun i => eqToHom (h i)))).trans
      (Boundary.pointwise_trans X (Y) (Z) f (fun i => l i ≫ eqToHom (h i)))

theorem boundaryComparison_doubleRho :
    boundaryComparison (family X) (familyHermitian X f) (familyHermitian (Y) k) =
      pointwise X (Z) (fun i => comparison (f i) (k i)) :=
  boundaryComparison_pointwise X f k

theorem boundaryComparison_inverseDualCompRho :
    boundaryComparison (family X) (familyHermitian X f)
      ((D).map (familyHermitian (fun i => (X i).conjugate) g)) =
      pointwise X (Z) (fun i => comparison (f i) ((reverseArrowOfTime V).map (g i))) := by
  refine Eq.trans ?_ (boundaryComparison_pointwise X f (fun i => (reverseArrowOfTime V).map (g i)))
  exact congrArg (boundaryComparison (family X) (familyHermitian X f))
    (Boundary.map_pointwise (reverseArrowOfTime V) (fun i => (X i).conjugate)
      (fun i => (X i).conjugate.conjugate.reversed) g)

theorem boundaryComparison_doubleConjugation
    (h : ∀ i, comparison (f i) (k i) = (X i).doubleConjugation) :
    boundaryComparison (family X) (familyHermitian X f) (familyHermitian (Y) k) =
      boundaryDoubleConjugation (family X) :=
  (boundaryComparison_doubleRho X f k).trans
    (((Boundary.pointwise_eq_iff X (Z) _ _).mpr h).trans (pointwise_doubleConjugation X))

theorem boundaryComparison_twist
    (h : ∀ i, comparison (f i) ((reverseArrowOfTime V).map (g i)) = (X i).interchange ≫ (X i).doubleConjugation) :
    boundaryComparison (family X) (familyHermitian X f)
      ((D).map (familyHermitian (fun i => (X i).conjugate) g)) =
      Boundary.twist (deckIso V) (family X) ≫ boundaryDoubleConjugation (family X) := by
  refine (boundaryComparison_inverseDualCompRho X f g).trans ?_
  refine ((Boundary.pointwise_eq_iff X (Z) _
    (fun i => (X i).interchange ≫ (X i).doubleConjugation)).mpr h).trans ?_
  rw [← Boundary.pointwise_twist X (deckIso V), ← pointwise_doubleConjugation X]
  exact (Boundary.pointwise_trans X X (Z) (fun i => (X i).interchange)
    (fun i => (X i).doubleConjugation)).symm

end Wormholes.Spatial.Germ.OrientedCoverWithNormal
