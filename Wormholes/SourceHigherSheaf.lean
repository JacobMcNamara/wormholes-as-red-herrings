module

public import Wormholes.SourceCoherentExcision
public import Wormholes.SourceModuli

/-!
# A sheaf 𝓧 of local source data (§3.1)

`X.Structures M` is the space 𝓧(M). Its points are the 𝓧-structures
on M. A path from x to f* y specifies an identification over f. Passing
to homotopy classes relative to the endpoints keeps the automorphisms
of each structure. It does not identify all points in one component.

Lean presents homotopy types by spaces. The topology used to define
paths here and the topology for varying sources in Axiom 4.4 have
different roles. See `Variation.onSections` in SourceHigherTopology.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory Opposite
open Wormholes.Spatial.Germ
open Coherent
open scoped unitInterval


universe u v h r
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

/-- A sheaf of spaces on smooth manifolds and local diffeomorphisms.
The cubical operations in `Diagram` record coherent pullback along chains
of maps. `descent` compares global sections with compatible local sections
by a weak homotopy equivalence. No bound on homotopy degree is imposed. -/
structure HigherSheaf (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) where
  presheaf : Diagram.{_,_,r} (Spacetime.{u} smoothModel)ᵒᵖ
  descent : presheaf.IsSheaf.{_,_,_,u} (Spacetime.site smoothModel)

namespace HigherSheaf

variable (X : HigherSheaf.{u,v,h,r} smoothModel)

/-- Take fundamental groupoids objectwise. Binary descent for the
resulting 𝓧-structures and their identifications is proved from the
sheaf condition, including fullness on overlaps. -/
def pathGroupoids : SmoothStack.{u,v,h,r,r} smoothModel .homotopy where
  value := X.presheaf.restrict.value
  groupoids := SpaceDiagram.groupoids _
  descent := Diagram.IsSheaf.fullDescent X.descent

abbrev Structures (M : Spacetime.{u} smoothModel) : TopCat.{r} := X.presheaf.obj (op M)

abbrev pull {M N : Spacetime.{u} smoothModel} (f : M ⟶ N) : C(X.Structures N,X.Structures M) :=
  X.presheaf.map f.op

def structuresEquiv (M : Spacetime.{u} smoothModel) : X.pathGroupoids.XStructure M ≃ X.Structures M :=
  FundamentalGroupoid.equiv _

variable {M N : Spacetime.{u} smoothModel}

theorem structuresEquiv_pull (f : M ⟶ N) (x : X.pathGroupoids.XStructure N) :
    X.structuresEquiv M ((X.pathGroupoids.pull f).obj x) = X.pull f (X.structuresEquiv N x) := rfl

def pathClassIso {Y : Type*} [TopologicalSpace Y] {a b : Y}
    (p : Path.Homotopic.Quotient a b) : FundamentalGroupoid.mk a ≅ FundamentalGroupoid.mk b :=
  asIso (FundamentalGroupoid.fromPath p)

/-- All identifications of the pulled-back section, including
nontrivial loops when the underlying map is the identity. -/
def identifications (f : M ⟶ N) (x : X.Structures M) (y : X.Structures N) :
    Path.Homotopic.Quotient x (X.pull f y) ≃
      ((X.structuresEquiv M).symm x ≅ (X.pathGroupoids.pull f).obj ((X.structuresEquiv N).symm y)) where
  toFun p := pathClassIso p
  invFun e := e.hom
  left_inv _ := rfl
  right_inv _ := Iso.ext rfl

/-- An 𝓧-isomorphism over a *diffeomorphism* f, in the path description
and in the category of 𝓧-manifolds. Compare `xLocalDiffeomorph` over
a local diffeomorphism in SourceHigherIdentifications. -/
def xIsoOver (f : M ≅ N) (x : X.Structures M) (y : X.Structures N) :
    Path.Homotopic.Quotient x (X.pull f.hom y) ≃
      {g : X.pathGroupoids.withStructure M ((X.structuresEquiv M).symm x) ≅ X.pathGroupoids.withStructure N
        ((X.structuresEquiv N).symm y)
        // (Pseudofunctor.CoGrothendieck.forget X.pathGroupoids.value).mapIso g = f} :=
  (X.identifications f.hom x y).trans (X.pathGroupoids.xIsoOver f _ _)

/-- Only now pass to 𝓧-isomorphism classes of closed 𝓧-manifolds. -/
def classOf (M : CompactBase.{u} smoothModel) (x : X.Structures M.val) : X.pathGroupoids.ClosedIsoClass :=
  X.pathGroupoids.classOf M ((X.structuresEquiv M.val).symm x)

theorem classOf_eq (M N : CompactBase.{u} smoothModel) (x : X.Structures M.val) (y : X.Structures N.val) :
    X.classOf M x = X.classOf N y ↔ ∃ f : M.val ≅ N.val, Joined x (X.pull f.hom y) := by
  rw [classOf,classOf,X.pathGroupoids.classOf_eq]
  apply exists_congr
  intro f
  let e := X.identifications f.hom x y
  constructor
  · rintro ⟨a⟩
    obtain ⟨p,_⟩ := Path.Homotopic.Quotient.mk_surjective (e.symm a)
    exact ⟨p⟩
  · rintro ⟨p⟩
    exact ⟨e (Path.Homotopic.Quotient.mk p)⟩

end HigherSheaf
end Wormholes.Source
